// png-squeeze-01: lossless PNG recompressor for 1280x720 screenshots.
//
// Strategy (from scratch): decode to RGBA, analyse (opaque? grey? distinct
// colours? single transparent key?), then try several lossless forms
// (palette with 3 orderings, grey / grey+alpha, RGB / RGBA, with tRNS key
// where it applies) crossed with 5 per-row filter strategies (fixed None,
// fixed Paeth, min-sum-of-|signed|, fewest distinct adjacent pairs,
// brute-force per-row deflate cost). Screen every combination at zlib
// level 6, re-encode the winner at level 9 with several configs, keep the
// smallest. Fully deterministic: no clock, no randomness, all tie-breaks
// by numeric value.
import { inflateSync, deflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- CRC-32 (PNG) ----------
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
    t[n] = c >>> 0;
  }
  return t;
})();
function crc32(buf) {
  let c = 0xFFFFFFFF;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xFF] ^ (c >>> 8);
  return (c ^ 0xFFFFFFFF) >>> 0;
}
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}
function be32(b, o) {
  return ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) >>> 0;
}

// ---------- PNG decode to RGBA ----------
function decodePng(data) {
  const SIG = [137, 80, 78, 71, 13, 10, 26, 10];
  for (let i = 0; i < 8; i++) if (data[i] !== SIG[i]) throw new Error('bad PNG signature');
  let pos = 8, w = 0, h = 0, bitDepth = 0, colorType = 0, interlace = 0;
  let plte = null, trns = null;
  const idat = [];
  while (pos + 8 <= data.length) {
    const len = be32(data, pos);
    const type = String.fromCharCode(data[pos + 4], data[pos + 5], data[pos + 6], data[pos + 7]);
    const chunk = data.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      w = be32(chunk, 0); h = be32(chunk, 4);
      bitDepth = chunk[8]; colorType = chunk[9]; interlace = chunk[12];
    } else if (type === 'PLTE') plte = chunk;
    else if (type === 'tRNS') trns = chunk;
    else if (type === 'IDAT') idat.push(Buffer.from(chunk));
    else if (type === 'IEND') break;
    pos += 12 + len;
  }
  if (bitDepth !== 8) throw new Error('bit depth != 8');
  if (interlace !== 0) throw new Error('interlaced');
  const channels = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colorType];
  if (!channels) throw new Error('bad colour type ' + colorType);
  const raw = inflateSync(Buffer.concat(idat));
  const rowBytes = w * channels;
  const rgba = new Uint8Array(w * h * 4);
  let p = 0;
  let prev = new Uint8Array(rowBytes);
  // tRNS key for grey/RGB sources (transparent colour key)
  let keyGrey = -1, keyRgb = -1;
  if (colorType === 0 && trns && trns.length >= 2) keyGrey = (trns[0] << 8) | trns[1];
  if (colorType === 2 && trns && trns.length >= 6) keyRgb = (trns[0] << 16) | (trns[2] << 8) | trns[4];
  for (let y = 0; y < h; y++) {
    const f = raw[p++];
    const row = raw.subarray(p, p + rowBytes); p += rowBytes;
    const cur = new Uint8Array(rowBytes);
    for (let x = 0; x < rowBytes; x++) {
      const a = x >= channels ? cur[x - channels] : 0;
      const b = prev[x];
      const c = x >= channels ? prev[x - channels] : 0;
      let v = row[x];
      if (f === 0) { /* none */ }
      else if (f === 1) v = (v + a) & 255;
      else if (f === 2) v = (v + b) & 255;
      else if (f === 3) v = (v + ((a + b) >> 1)) & 255;
      else if (f === 4) v = (v + paeth(a, b, c)) & 255;
      else throw new Error('bad filter ' + f);
      cur[x] = v;
    }
    prev = cur;
    for (let x = 0; x < w; x++) {
      const o = (y * w + x) * 4;
      if (colorType === 6) {
        rgba[o] = cur[x * 4]; rgba[o + 1] = cur[x * 4 + 1];
        rgba[o + 2] = cur[x * 4 + 2]; rgba[o + 3] = cur[x * 4 + 3];
      } else if (colorType === 2) {
        rgba[o] = cur[x * 3]; rgba[o + 1] = cur[x * 3 + 1]; rgba[o + 2] = cur[x * 3 + 2];
        rgba[o + 3] = (keyRgb >= 0 && ((cur[x * 3] << 16) | (cur[x * 3 + 1] << 8) | cur[x * 3 + 2]) === keyRgb) ? 0 : 255;
      } else if (colorType === 0) {
        const g = cur[x];
        rgba[o] = g; rgba[o + 1] = g; rgba[o + 2] = g;
        rgba[o + 3] = (keyGrey >= 0 && g === keyGrey) ? 0 : 255;
      } else if (colorType === 4) {
        const g = cur[x * 2];
        rgba[o] = g; rgba[o + 1] = g; rgba[o + 2] = g; rgba[o + 3] = cur[x * 2 + 1];
      } else if (colorType === 3) {
        const idx = cur[x];
        rgba[o] = plte[idx * 3]; rgba[o + 1] = plte[idx * 3 + 1]; rgba[o + 2] = plte[idx * 3 + 2];
        rgba[o + 3] = (trns && idx < trns.length) ? trns[idx] : 255;
      }
    }
  }
  return { w, h, rgba };
}

// ---------- Analysis ----------
function analyse(rgba, w, h) {
  const n = w * h;
  let opaque = true, grey = true;
  const counts = new Map();   // rgbaword -> count
  const firstSeen = new Map(); // rgbaword -> first pixel index
  let many = false;
  let keyOk = true;
  let transparentRgb = -1;
  for (let i = 0; i < n; i++) {
    const r = rgba[i * 4], g = rgba[i * 4 + 1], b = rgba[i * 4 + 2], a = rgba[i * 4 + 3];
    if (a !== 255) opaque = false;
    if (r !== g || g !== b) grey = false;
    const word = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
    if (!counts.has(word)) {
      if (counts.size >= 256) many = true;
      else { counts.set(word, 1); firstSeen.set(word, i); }
    } else counts.set(word, counts.get(word) + 1);
    if (a === 0) {
      const rgb = (r << 16) | (g << 8) | b;
      if (transparentRgb === -1) transparentRgb = rgb;
      else if (transparentRgb !== rgb) keyOk = false;
    } else if (a !== 255) keyOk = false; // partial alpha: no single key
  }
  // A transparent key is usable only if no opaque pixel shares that RGB.
  let keyRgb = -1;
  if (!opaque && keyOk && transparentRgb !== -1) {
    let clash = false;
    for (let i = 0; i < n; i++) {
      if (rgba[i * 4 + 3] === 255) {
        const rgb = (rgba[i * 4] << 16) | (rgba[i * 4 + 1] << 8) | rgba[i * 4 + 2];
        if (rgb === transparentRgb) { clash = true; break; }
      }
    }
    if (!clash) keyRgb = transparentRgb;
  }
  return { opaque, grey, many, counts, firstSeen, keyRgb };
}

// ---------- Forms ----------
// A form: { type, bpp, data, plte (Uint8Array|null), trns (Uint8Array|null) }
function buildForms(info, rgba, w, h) {
  const forms = [];
  const n = w * h;
  const wordOf = (i) => ((rgba[i * 4] << 24) | (rgba[i * 4 + 1] << 16) | (rgba[i * 4 + 2] << 8) | rgba[i * 4 + 3]) >>> 0;
  if (!info.many) {
    // Palette forms, three orderings. Primary key: alpha ascending (all
    // non-opaque entries first, so tRNS only needs the leading run).
    const entries = [...info.counts.keys()].map((word) => ({
      word,
      r: (word >>> 24) & 255, g: (word >>> 16) & 255,
      b: (word >>> 8) & 255, a: word & 255,
      count: info.counts.get(word),
      fs: info.firstSeen.get(word),
      lum: 299 * ((word >>> 24) & 255) + 587 * ((word >>> 16) & 255) + 114 * ((word >>> 8) & 255),
    }));
    const orders = [
      (x, y) => (x.a - y.a) || (y.count - x.count) || (x.word - y.word),
      (x, y) => (x.a - y.a) || (x.lum - y.lum) || (x.word - y.word),
      (x, y) => (x.a - y.a) || (x.fs - y.fs) || (x.word - y.word),
    ];
    for (const cmp of orders) {
      const sorted = [...entries].sort(cmp);
      const index = new Map();
      const plte = new Uint8Array(sorted.length * 3);
      const alphas = [];
      sorted.forEach((e, idx) => {
        index.set(e.word, idx);
        plte[idx * 3] = e.r; plte[idx * 3 + 1] = e.g; plte[idx * 3 + 2] = e.b;
        if (e.a < 255) alphas.push(e.a);
      });
      // tRNS covers exactly the leading non-opaque run (alpha-asc order).
      let trns = null;
      if (alphas.length > 0) {
        trns = new Uint8Array(alphas.length);
        for (let i = 0; i < alphas.length; i++) trns[i] = alphas[i];
      }
      const data = new Uint8Array(n);
      for (let i = 0; i < n; i++) data[i] = index.get(wordOf(i));
      forms.push({ type: 3, bpp: 1, data, plte, trns });
    }
    if (info.grey) {
      // Grey channel form alongside palette; screening picks the winner.
      forms.push(greyForm(info, rgba, w, h));
    }
    // Non-grey with <=256 colours: palette forms only.
    return forms;
  }
  // Many colours: channel form only.
  if (info.grey) return [greyForm(info, rgba, w, h)];
  if (info.opaque || info.keyRgb >= 0) {
    const data = new Uint8Array(n * 3);
    for (let i = 0; i < n; i++) {
      data[i * 3] = rgba[i * 4]; data[i * 3 + 1] = rgba[i * 4 + 1]; data[i * 3 + 2] = rgba[i * 4 + 2];
    }
    let trns = null;
    if (!info.opaque && info.keyRgb >= 0) {
      trns = new Uint8Array(6);
      trns[0] = 0; trns[1] = (info.keyRgb >>> 16) & 255;
      trns[2] = 0; trns[3] = (info.keyRgb >>> 8) & 255;
      trns[4] = 0; trns[5] = info.keyRgb & 255;
    }
    return [{ type: 2, bpp: 3, data, plte: null, trns }];
  }
  return [{ type: 6, bpp: 4, data: rgba.slice(), plte: null, trns: null }];
}
function greyForm(info, rgba, w, h) {
  const n = w * h;
  if (info.opaque || info.keyRgb >= 0) {
    const data = new Uint8Array(n);
    for (let i = 0; i < n; i++) data[i] = rgba[i * 4];
    let trns = null;
    if (!info.opaque && info.keyRgb >= 0) {
      trns = new Uint8Array(2);
      trns[0] = 0; trns[1] = (info.keyRgb >>> 16) & 255;
    }
    return { type: 0, bpp: 1, data, plte: null, trns };
  }
  const data = new Uint8Array(n * 2);
  for (let i = 0; i < n; i++) { data[i * 2] = rgba[i * 4]; data[i * 2 + 1] = rgba[i * 4 + 3]; }
  return { type: 4, bpp: 2, data, plte: null, trns: null };
}

// ---------- Row filtering ----------
function filterRow(raw, up, bpp, f) {
  const out = new Uint8Array(raw.length + 1);
  out[0] = f;
  for (let i = 0; i < raw.length; i++) {
    const x = raw[i];
    const a = i >= bpp ? raw[i - bpp] : 0;
    const b = up ? up[i] : 0;
    const c = (i >= bpp && up) ? up[i - bpp] : 0;
    let v;
    if (f === 0) v = x;
    else if (f === 1) v = x - a;
    else if (f === 2) v = x - b;
    else if (f === 3) v = x - ((a + b) >> 1);
    else v = x - paeth(a, b, c);
    out[i + 1] = v & 255;
  }
  return out;
}
function minsumCost(row) {
  let s = 0;
  for (let i = 1; i < row.length; i++) { const b = row[i]; s += b > 127 ? 256 - b : b; }
  return s;
}
function pairsCost(row) {
  const seen = new Set();
  for (let i = 1; i + 1 < row.length; i++) seen.add((row[i] << 8) | row[i + 1]);
  return seen.size;
}
// Filter a whole form's data with one strategy. Returns filtered bytes
// (filter byte + data per row).
function filterForm(data, w, h, bpp, strategy) {
  const rowBytes = w * bpp;
  const out = new Uint8Array(h * (rowBytes + 1));
  const zero = new Uint8Array(rowBytes);
  let prevFilteredLen = 0; // bytes of filtered output already emitted
  for (let y = 0; y < h; y++) {
    const raw = data.subarray(y * rowBytes, (y + 1) * rowBytes);
    const up = y > 0 ? data.subarray((y - 1) * rowBytes, y * rowBytes) : zero;
    let chosen;
    if (strategy === 0) chosen = filterRow(raw, up, bpp, 0);
    else if (strategy === 1) chosen = filterRow(raw, up, bpp, 4);
    else {
      const cands = [0, 1, 2, 3, 4].map((f) => filterRow(raw, up, bpp, f));
      if (strategy === 2) {
        let best = 0, bestCost = Infinity;
        for (let f = 0; f < 5; f++) {
          const c = minsumCost(cands[f]);
          if (c < bestCost) { bestCost = c; best = f; }
        }
        chosen = cands[best];
      } else if (strategy === 3) {
        let best = 0, bestCost = Infinity;
        for (let f = 0; f < 5; f++) {
          const c = pairsCost(cands[f]);
          if (c < bestCost) { bestCost = c; best = f; }
        }
        chosen = cands[best];
      } else {
        // brute: per-row deflate cost with previous filtered output as dictionary
        const dictStart = Math.max(0, prevFilteredLen - 32768);
        const dict = Buffer.from(out.subarray(dictStart, prevFilteredLen));
        let best = 0, bestCost = Infinity;
        for (let f = 0; f < 5; f++) {
          const c = deflateSync(cands[f], { level: 4, memLevel: 9, dictionary: dict }).length;
          if (c < bestCost) { bestCost = c; best = f; }
        }
        chosen = cands[best];
      }
    }
    out.set(chosen, y * (rowBytes + 1));
    prevFilteredLen += chosen.length;
  }
  return out;
}

// ---------- PNG write ----------
function chunk(type, data) {
  const tb = Buffer.from(type, 'ascii');
  const out = Buffer.alloc(12 + data.length);
  out.writeUInt32BE(data.length, 0);
  tb.copy(out, 4);
  Buffer.from(data).copy(out, 8);
  out.writeUInt32BE(crc32(Buffer.concat([tb, Buffer.from(data)])), 8 + data.length);
  return out;
}
function encodePng(form, zlibBytes, w, h) {
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(w, 0); ihdr.writeUInt32BE(h, 4);
  ihdr[8] = 8; ihdr[9] = form.type; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  const parts = [Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr)];
  if (form.plte) parts.push(chunk('PLTE', form.plte));
  if (form.trns) parts.push(chunk('tRNS', form.trns));
  parts.push(chunk('IDAT', zlibBytes));
  parts.push(chunk('IEND', new Uint8Array(0)));
  return Buffer.concat(parts);
}

// ---------- Per-instance squeeze ----------
function squeeze(rgba, w, h) {
  const info = analyse(rgba, w, h);
  const forms = buildForms(info, rgba, w, h);
  let best = null;
  for (const form of forms) {
    const overhead = (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
    for (let s = 0; s < 5; s++) {
      const filtered = filterForm(form.data, w, h, form.bpp, s);
      const z = deflateSync(filtered, { level: 6, memLevel: 8 });
      const total = z.length + overhead;
      if (!best || total < best.total) best = { form, filtered, total };
    }
  }
  // Final encode of the winner: several level-9 configs, keep smallest.
  const configs = [
    { level: 9, memLevel: 9 },
    { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
    { level: 9, memLevel: 8 },
    { level: 9, memLevel: 9, strategy: constants.Z_FIXED },
  ];
  let bestZ = null;
  for (const cfg of configs) {
    const z = deflateSync(best.filtered, cfg);
    if (!bestZ || z.length < bestZ.length) bestZ = z;
  }
  return encodePng(best.form, bestZ, w, h);
}

// ---------- Main ----------
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const png = squeeze(image.rgba, image.w, image.h);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), png);
}
