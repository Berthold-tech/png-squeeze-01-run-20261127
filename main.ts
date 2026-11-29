// PNG Squeezer — lossless screenshot re-encoder for make.fun bounty
// png-squeeze-01-run-20261127. Pure Node 22, no dependencies, deterministic.
//
// Pipeline per image:
//   1. Decode the input PNG to RGBA (own decoder; input is a stored type-6 PNG).
//   2. Analyse pixels once: opaque / grey / distinct colours (<=256) / single
//      transparent key. Pick candidate colour forms (palette by count and by
//      luminance, grey, grey+alpha, RGB, RGBA, plus tRNS-key forms).
//   3. For every form, screen filter choices (fixed 0-4, min-sum, fewest-pairs,
//      per-row brute force weighed by real deflate cost) with zlib level 6 and
//      keep the smallest (zlib bytes + PLTE/tRNS chunk bytes).
//   4. Re-encode the winner with an optimal-parsing DEFLATE writer of our own:
//      hash-chain LZ77 match search, shortest-path (DP) parsing with a Huffman
//      cost model iterated twice, fixed-size blocks each emitted as fixed or
//      dynamic Huffman, whichever is fewer bits. Falls back to zlib level 9
//      with the same filtered data if anything unexpected happens.
// Determinism: every budget (chain length, block size, iteration count) is a
// fixed constant of the input size; no clock, no randomness, no environment.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

// ---------------------------------------------------------------- tables
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// Length-symbol index for every length 3..258 (0 = not a length).
const LEN_SYM = new Int16Array(259);
const LEN_SYM_EXTRA = new Int16Array(259);
for (let s = 0; s < 29; s++) {
  const lo = LEN_BASE[s];
  const hi = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
  for (let l = lo; l <= hi; l++) { LEN_SYM[l] = 257 + s; LEN_SYM_EXTRA[l] = LEN_EXTRA[s]; }
}
const DIST_SYM = new Int16Array(32769);
const DIST_SYM_EXTRA = new Int16Array(32769);
for (let s = 0; s < 30; s++) {
  const lo = DIST_BASE[s];
  const hi = s === 29 ? 32768 : DIST_BASE[s + 1] - 1;
  for (let d = lo; d <= hi; d++) { DIST_SYM[d] = s; DIST_SYM_EXTRA[d] = DIST_EXTRA[s]; }
}
// Fixed Huffman code lengths.
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);
// Length-code boundary starts (for truncated-match candidates in the DP).
const LEN_BOUNDS = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227];
const TRUNC = new Int16Array(259);
for (let l = 3; l <= 258; l++) { let t = 0; for (const b of LEN_BOUNDS) if (b < l) t = b; TRUNC[l] = t; }
function matchLen(data, a, b, cap) {
  let l = 0;
  while (l + 4 <= cap) {
    const x = data[a + l] | (data[a + l + 1] << 8) | (data[a + l + 2] << 16) | (data[a + l + 3] << 24);
    const y = data[b + l] | (data[b + l + 1] << 8) | (data[b + l + 2] << 16) | (data[b + l + 3] << 24);
    if (x !== y) break;
    l += 4;
  }
  while (l < cap && data[a + l] === data[b + l]) l++;
  return l;
}

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------- PNG I/O
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function pngOf(chunks) {
  let size = 8;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(w, h, ct) {
  const d = new Uint8Array(13);
  new DataView(d.buffer).setUint32(0, w);
  new DataView(d.buffer).setUint32(4, h);
  d[8] = 8; d[9] = ct;
  return d;
}
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
// Decode any accepted PNG (bit depth 8, types 0/2/3/4/6, non-interlaced) to RGBA.
function decodePng(bytes) {
  if (bytes.length < 8 || SIG.some((b, i) => bytes[i] !== b)) throw new Error('bad signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, header = null, palette = null, trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error('bad CRC ' + type);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      header = { width: view.getUint32(at - len - 4 + 0) || 0, height: 0, colourType: data[9] };
      // Re-read width/height from the IHDR data itself (not from `at` arithmetic).
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header.width = dv.getUint32(0); header.height = dv.getUint32(4);
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error('unexpected chunk ' + type);
  }
  if (!header || !ended || idat.length === 0) throw new Error('incomplete PNG');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  if (raw.length !== height * (stride + 1)) throw new Error('bad inflated size');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    else if (ft === 4) for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? samples[o + i - bpp] : 0, b = y > 0 ? samples[p + i] : 0, c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
      samples[o + i] = raw[src + i] + paeth(a, b, c);
    } else throw new Error('bad filter ' + ft);
  }
  const n = width * height, rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s]; rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = palette[e * 3]; rgba[d + 1] = palette[e * 3 + 1]; rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- filters
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0, b = prev === null ? 0 : prev[i], c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}
// Filter `samples` (height rows of width*bpp) by `choice`: fixed 0-4, 'minsum',
// 'pairs', or 'brute' (per row, real deflate cost after the previous 32 KiB).
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [0, 1, 2, 3, 4].map((t) => { const r = new Uint8Array(stride + 1); r[0] = t; return r; });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - 32768), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- analysis
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = rgba.byteOffset % 4 === 0 ? new Uint32Array(rgba.buffer, rgba.byteOffset, n) : new Uint32Array(new Uint8Array(rgba).buffer);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); }
      else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
    });
  }
  return { opaque, grey, colours };
}
// The one fully-transparent value the image may key by tRNS instead of an
// alpha channel: every non-opaque pixel is that exact value at alpha 0, and no
// opaque pixel uses the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0, tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = rgba.byteOffset % 4 === 0 ? new Uint32Array(rgba.buffer, rgba.byteOffset, n) : new Uint32Array(new Uint8Array(rgba).buffer);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}
// Candidate colour forms for an image, each with the filter choices to screen.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', [0]], ['luminance', [0, 'minsum', 'brute']]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 2, 4, 'minsum', 'pairs', 'brute'] });
  return forms;
}
const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
// Screen all forms x filter choices with zlib level 6; return the winner.
function screen(rgba, width, height) {
  let best = null;
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, { level: 6, memLevel: 8 });
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) best = { form, choice, data, bytes };
    }
  }
  return best;
}

// ---------------------------------------------------------------- Huffman
// Canonical Huffman code lengths from symbol frequencies, capped at maxBits.
// Tree built with a simple selection loop (alphabet <= 288); over-long codes
// are fixed with the package-merge-free "move one leaf down" redistribution
// used by zlib's gen_bitlen: bl_count is repaired, then lengths are reassigned
// to symbols in decreasing frequency order, which keeps a valid prefix code.
function buildLengths(freq, maxBits) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  let symbols = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) symbols.push(i);
  if (symbols.length === 0) return lens;
  if (symbols.length === 1) {
    // A single symbol still needs a second code in a dynamic block; give the
    // dummy (next symbol, or 0) length 1 as well.
    lens[symbols[0]] = 1;
    const dummy = symbols[0] === 0 ? 1 : 0;
    if (dummy < n) lens[dummy] = 1;
    return lens;
  }
  // Huffman tree: nodes are [freq, left, right, symbol]; leaves carry symbol.
  const nodes = symbols.map((s) => ({ f: freq[s], sym: s, l: null, r: null }));
  const alive = [...nodes];
  while (alive.length > 1) {
    let i1 = 0, i2 = 1;
    if (alive[i2].f < alive[i1].f) { const t = i1; i1 = i2; i2 = t; }
    for (let i = 2; i < alive.length; i++) {
      if (alive[i].f < alive[i1].f) { i2 = i1; i1 = i; }
      else if (alive[i].f < alive[i2].f) i2 = i;
    }
    const a = alive[i1], b = alive[i2];
    const parent = { f: a.f + b.f, sym: -1, l: a, r: b };
    alive.splice(Math.max(i1, i2), 1);
    alive.splice(Math.min(i1, i2), 1);
    alive.push(parent);
  }
  const depth = (node, d) => {
    if (node.sym >= 0) { lens[node.sym] = d; return; }
    depth(node.l, d + 1); depth(node.r, d + 1);
  };
  depth(alive[0], 0);
  let maxLen = 0;
  for (const s of symbols) if (lens[s] > maxLen) maxLen = lens[s];
  if (maxLen <= maxBits) return lens;
  // Over-long codes: clamp them to maxBits, then repair the Kraft excess.
  // With over-long codes counted at length maxBits the Kraft sum exceeds 1
  // by an exact multiple of 2^-maxBits; each repair step splits one code of
  // length m < maxBits into two of length m+1 (Kraft-neutral) and drops one
  // code of length maxBits (Kraft -2^-maxBits), so the sum lands exactly on
  // 1. Lengths are then reassigned to symbols in decreasing frequency order.
  return limitLengths(freq, symbols, lens, maxBits);
}
// Repair Huffman lengths that exceed maxBits (see buildLengths). Returns a
// new lengths array with Kraft sum exactly 1 and every length <= maxBits.
function limitLengths(freq, symbols, lens, maxBits) {
  const c = new Int32Array(maxBits + 1); // c[l] exact for l < maxBits; c[maxBits] counts lengths >= maxBits
  for (const s of symbols) { const l = lens[s]; if (l >= maxBits) c[maxBits]++; else c[l]++; }
  let units = c[maxBits];
  for (let l = 1; l < maxBits; l++) units += c[l] * (1 << (maxBits - l));
  let excess = units - (1 << maxBits);
  while (excess > 0) {
    let m = maxBits - 1;
    while (c[m] === 0) m--;
    c[m]--;
    c[m + 1] += 2;
    c[maxBits]--;
    excess -= 1;
  }
  const out = new Uint8Array(freq.length);
  const order = [...symbols].sort((a, b) => freq[b] - freq[a] || a - b);
  let k = 0;
  for (let l = 1; l <= maxBits; l++) for (let j = 0; j < c[l]; j++) out[order[k++]] = l;
  return out;
}
// Canonical codes from lengths: returns {codes, lens} (codes as bit-reversed
// values ready for LSB-first output).
function canonicalCodes(lens) {
  const maxBits = Math.max(0, ...lens);
  const blCount = new Int32Array(maxBits + 1);
  for (const l of lens) if (l > 0) blCount[l]++;
  const nextCode = new Int32Array(maxBits + 2);
  let code = 0;
  for (let b = 1; b <= maxBits; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Uint32Array(lens.length);
  for (let s = 0; s < lens.length; s++) {
    const l = lens[s];
    if (l === 0) continue;
    codes[s] = reverseBits(nextCode[l]++, l);
  }
  return { codes, lens, maxBits };
}
function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

// ---------------------------------------------------------------- bit writer
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  put(code, len) {
    this.acc |= code << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.nbits -= 8; }
  }
  alignByte() {
    if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; }
  }
  finish() {
    this.alignByte();
    return new Uint8Array(this.bytes);
  }
}

// ------------------------------------------------------- dynamic header plan
// RLE-encode the lit/len + dist code lengths (symbols 16/17/18) and build the
// code-length code. Returns everything needed to write the header and its
// exact bit cost (excluding the leading 3 block bits).
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function planDynamicHeader(litLens, distLens) {
  let hlit = 29, hdist = 29;
  while (hlit > 0 && litLens[256 + hlit] === 0) hlit--;
  while (hdist > 0 && distLens[hdist] === 0) hdist--;
  const all = [];
  for (let i = 0; i <= 256 + hlit; i++) all.push(litLens[i]);
  for (let i = 0; i <= hdist; i++) all.push(distLens[i]);
  // RLE tokens: {sym, extra, extraBits}
  const tokens = [];
  let i = 0;
  while (i < all.length) {
    const v = all[i];
    let run = 1;
    while (i + run < all.length && all[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const take = Math.min(left, 138); tokens.push({ sym: 18, extra: take - 11, bits: 7 }); left -= take; }
      if (left >= 3) { tokens.push({ sym: 17, extra: left - 3, bits: 3 }); left = 0; }
      while (left > 0) { tokens.push({ sym: 0, extra: 0, bits: 0 }); left--; }
    } else {
      tokens.push({ sym: v, extra: 0, bits: 0 });
      let left = run - 1;
      while (left >= 3) { const take = Math.min(left, 6); tokens.push({ sym: 16, extra: take - 3, bits: 2 }); left -= take; }
      while (left > 0) { tokens.push({ sym: v, extra: 0, bits: 0 }); left--; }
    }
    i += run;
  }
  const clFreq = new Uint32Array(19);
  for (const t of tokens) clFreq[t.sym]++;
  const clLens = buildLengths(clFreq, 7);
  const cl = canonicalCodes(clLens);
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  let bits = 14 + 3 * hclen;
  for (const t of tokens) bits += clLens[t.sym] + t.bits;
  return { hlit, hdist, hclen, tokens, clLens, clCodes: cl.codes, bits };
}
function writeDynamicHeader(w, plan) {
  w.put(plan.hlit, 5);
  w.put(plan.hdist, 5);
  w.put(plan.hclen - 4, 4);
  for (let i = 0; i < plan.hclen; i++) w.put(plan.clLens[CL_ORDER[i]], 3);
  for (const t of plan.tokens) {
    w.put(plan.clCodes[t.sym], plan.clLens[t.sym]);
    if (t.bits > 0) w.put(t.extra, t.bits);
  }
}

// ------------------------------------------------------- optimal DEFLATE
const MAX_CHAIN = 16;          // hash-chain candidates visited per position
const BLOCK_MAX = 262144;      // max input bytes per DEFLATE block
const BLOCK_MIN = 16384;

const FIXED_LIT = canonicalCodes(FIXED_LIT_LEN);
const FIXED_DIST = canonicalCodes(FIXED_DIST_LEN);

function hash3(d, i) {
  return ((((d[i] << 16) | (d[i + 1] << 8) | d[i + 2]) * 0x9e3779b1) >>> 14) & 0x3ffff;
}

// One optimal-parse pass over data[base, base+len): DP shortest path with the
// given per-symbol bit costs. `state` carries the global hash chains (head /
// prev) so matches may reach into earlier blocks; `headSnap` is the head table
// as it was at this block's start (restored by the caller before each pass).
// Returns {syms} where each symbol is [litOrLenSym, len, dist] (len=0 literal).
function optimalPass(data, base, len, litCost, lenCost, distCost, state) {
  const { head, prev, frun } = state;
  const N = data.length;
  const dp = new Float64Array(len + 1).fill(Infinity);
  const prevLen = new Int16Array(len + 1);
  const prevDist = new Int32Array(len + 1);
  dp[0] = 0;
  const cands = [];
  for (let i = 0; i < len; i++) {
    const pos = base + i;
    const di = dp[i];
    if (di === Infinity) continue;
    const maxLen = Math.min(258, len - i);
    // Literal transition.
    const litC = di + litCost[data[pos]];
    if (litC < dp[i + 1]) { dp[i + 1] = litC; prevLen[i + 1] = 0; }
    if (maxLen >= 3 && pos + 2 < N) {
      cands.length = 0;
      // A distance-1 match at pos is valid only as far as the run of equal
      // bytes starting at pos-1 continues: frun[pos-1]-1 (a past run length
      // says nothing about the bytes ahead — that was a real bug).
      const runLen = pos > 0 ? Math.min(frun[pos - 1] - 1, maxLen) : 0;
      if (runLen >= 3) cands.push([runLen, 1]);
      let bestLen = runLen;
      if (runLen < maxLen && pos >= state.rowLen) {
        const sl = matchLen(data, pos - state.rowLen, pos, Math.min(maxLen, N - (pos - state.rowLen)));
        if (sl >= 3 && sl > bestLen) { cands.push([sl, state.rowLen]); bestLen = sl; }
      }
      if (bestLen < maxLen) {
        const h = hash3(data, pos);
        let cur = head[h];
        let count = 0;
        // Adaptive chain depth: a long match already found (run / row above)
        // needs only a few more candidates; a short best match is exactly
        // where a distant long match pays, so search deep there. This keeps
        // most of a deep chain's quality at a fraction of its cost.
        while (cur >= 0 && count < (bestLen >= 32 ? 8 : 64)) {
          const dist = pos - cur;
          if (dist > 32768) break;
          count++;
          const l = matchLen(data, cur, pos, Math.min(maxLen, N - cur));
          if (l >= 3 && l > bestLen) {
            cands.push([l, dist]);
            bestLen = l;
            if (l >= maxLen) break;
          }
          cur = prev[cur];
        }
      }
      for (let c = 0; c < cands.length; c++) {
        const L = cands[c][0], D = cands[c][1];
        const dc = distCost[D];
        const full = di + lenCost[L] + dc;
        if (full < dp[i + L]) { dp[i + L] = full; prevLen[i + L] = L; prevDist[i + L] = D; }
        // Truncated to the largest length-code boundary below L.
        const trunc = TRUNC[L];
        if (trunc >= 3) {
          const tc = di + lenCost[trunc] + dc;
          if (tc < dp[i + trunc]) { dp[i + trunc] = tc; prevLen[i + trunc] = trunc; prevDist[i + trunc] = D; }
        }
      }
      // Insert this position into the hash chain.
      const h = hash3(data, pos);
      prev[pos] = head[h];
      head[h] = pos;
    }
  }
  // Backtrack into symbols (collected backwards, then reversed).
  const rev = [];
  let p = len;
  while (p > 0) {
    const L = prevLen[p];
    if (L === 0) { rev.push([data[base + p - 1], 0, 0]); p -= 1; }
    else { rev.push([LEN_SYM[L], L, prevDist[p]]); p -= L; }
  }
  rev.reverse();
  return rev;
}

function symbolFreqs(syms) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  for (const [s, L, D] of syms) {
    if (L === 0) litFreq[s]++;
    else { litFreq[s]++; distFreq[DIST_SYM[D]]++; }
  }
  litFreq[256]++; // end-of-block
  return { litFreq, distFreq };
}
function fixedCostOf(syms) {
  let bits = 7; // end-of-block symbol 256 at 7 bits
  for (const [s, L, D] of syms) {
    if (L === 0) bits += FIXED_LIT_LEN[s];
    else bits += FIXED_LIT_LEN[s] + LEN_SYM_EXTRA[L] + 5 + DIST_SYM_EXTRA[D];
  }
  return bits;
}
function dynamicCostOf(syms, litLens, distLens) {
  let bits = litLens[256];
  for (const [s, L, D] of syms) {
    if (L === 0) bits += litLens[s];
    else bits += litLens[s] + LEN_SYM_EXTRA[L] + distLens[DIST_SYM[D]] + DIST_SYM_EXTRA[D];
  }
  return bits;
}
// Our own zlib stream for `data`: optimal-parse DEFLATE, block split.
function deflateOptimal(data, rowLen = 0) {
  const N = data.length;
  const blockLen = Math.min(BLOCK_MAX, Math.max(BLOCK_MIN, Math.ceil(N / 8)));
  // Forward run lengths: frun[i] = how many equal bytes start at i.
  const frun = new Int32Array(N + 1);
  for (let i = N - 1; i >= 0; i--) frun[i] = data[i] === data[i + 1] ? frun[i + 1] + 1 : 1;
  const state = { head: new Int32Array(262144).fill(-1), prev: new Int32Array(N), frun };
  const w = new BitWriter();
  const litCostFixed = new Float64Array(256);
  for (let i = 0; i < 256; i++) litCostFixed[i] = FIXED_LIT_LEN[i];
  const lenCostFixed = new Float64Array(259);
  for (let l = 3; l <= 258; l++) lenCostFixed[l] = FIXED_LIT_LEN[LEN_SYM[l]] + LEN_SYM_EXTRA[l];
  const distCostFixed = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) distCostFixed[d] = 5 + DIST_SYM_EXTRA[d];

  for (let base = 0; base < N; base += blockLen) {
    const len = Math.min(blockLen, N - base);
    const last = base + len >= N;
    const headSnap = state.head.slice();
    // Pass 1: fixed Huffman cost model.
    const syms1 = optimalPass(data, base, len, litCostFixed, lenCostFixed, distCostFixed, state);
    const f1 = symbolFreqs(syms1);
    const litLens1 = buildLengths(f1.litFreq, 15);
    const distLens1 = buildLengths(f1.distFreq, 15);
    // Pass 2: dynamic cost model from pass 1 frequencies.
    const litCost2 = new Float64Array(256);
    for (let i = 0; i < 256; i++) litCost2[i] = litLens1[i] === 0 ? 15 : litLens1[i];
    const lenCost2 = new Float64Array(259);
    for (let l = 3; l <= 258; l++) lenCost2[l] = (litLens1[LEN_SYM[l]] === 0 ? 15 : litLens1[LEN_SYM[l]]) + LEN_SYM_EXTRA[l];
    const distCost2 = new Float64Array(32769);
    for (let d = 1; d <= 32768; d++) distCost2[d] = (distLens1[DIST_SYM[d]] === 0 ? 15 : distLens1[DIST_SYM[d]]) + DIST_SYM_EXTRA[d];
    state.head.set(headSnap);
    const syms = optimalPass(data, base, len, litCost2, lenCost2, distCost2, state);
    const f2 = symbolFreqs(syms);
    const litLens = buildLengths(f2.litFreq, 15);
    const distLens = buildLengths(f2.distFreq, 15);
    const fixedBits = 3 + fixedCostOf(syms);
    const plan = planDynamicHeader(litLens, distLens);
    const dynBits = 3 + plan.bits + dynamicCostOf(syms, litLens, distLens);
    if (dynBits < fixedBits) {
      const litC = canonicalCodes(litLens);
      const distC = canonicalCodes(distLens);
      w.put(last ? 1 : 0, 1);
      w.put(2, 2); // dynamic Huffman
      writeDynamicHeader(w, plan);
      for (const [s, L, D] of syms) {
        if (L === 0) w.put(litC.codes[s], litC.lens[s]);
        else {
          w.put(litC.codes[s], litC.lens[s]);
          if (LEN_SYM_EXTRA[L] > 0) w.put(L - LEN_BASE[LEN_SYM[L] - 257], LEN_SYM_EXTRA[L]);
          const ds = DIST_SYM[D];
          w.put(distC.codes[ds], distC.lens[ds]);
          if (DIST_SYM_EXTRA[D] > 0) w.put(D - DIST_BASE[ds], DIST_SYM_EXTRA[D]);
        }
      }
      w.put(litC.codes[256], litC.lens[256]);
    } else {
      w.put(last ? 1 : 0, 1);
      w.put(1, 2); // fixed Huffman
      for (const [s, L, D] of syms) {
        if (L === 0) w.put(FIXED_LIT.codes[s], FIXED_LIT.lens[s]);
        else {
          w.put(FIXED_LIT.codes[s], FIXED_LIT.lens[s]);
          if (LEN_SYM_EXTRA[L] > 0) w.put(L - LEN_BASE[LEN_SYM[L] - 257], LEN_SYM_EXTRA[L]);
          const ds = DIST_SYM[D];
          w.put(FIXED_DIST.codes[ds], 5);
          if (DIST_SYM_EXTRA[D] > 0) w.put(D - DIST_BASE[ds], DIST_SYM_EXTRA[D]);
        }
      }
      w.put(FIXED_LIT.codes[256], 7);
    }
  }
  const deflated = w.finish();
  const out = new Uint8Array(2 + deflated.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  out.set(deflated, 2);
  new DataView(out.buffer).setUint32(2 + deflated.length, adler32(data));
  return out;
}

// ---------------------------------------------------------------- encode one
function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}
function encodeImage(rgba, width, height) {
  const best = screen(rgba, width, height);
  const zlib = deflateOptimal(best.data, width * best.form.bpp + 1);
  return pngOfForm(width, height, best.form, zlib);
}
// Safe fallback: same screened form/filter, plain zlib level 9.
function encodeFallback(rgba, width, height) {
  const best = screen(rgba, width, height);
  const zlib = deflateSync(best.data, { level: 9 });
  return pngOfForm(width, height, best.form, zlib);
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const inPath = join(I, id, 'image.png');
  const outDir = join(O, id);
  mkdirSync(outDir, { recursive: true });
  const input = readFileSync(inPath);
  let out = null;
  try {
    const { width, height, rgba } = decodePng(new Uint8Array(input));
    try { out = encodeImage(rgba, width, height); }
    catch { out = encodeFallback(rgba, width, height); }
  } catch { out = null; }
  // Last resort: an exact copy is still a valid (if scoreless) answer.
  writeFileSync(join(outDir, 'image.png'), out ?? input);
}
