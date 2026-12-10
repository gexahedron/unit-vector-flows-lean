const Transport69a1 = (() => {
  "use strict";
  const HARD = 256 * 1024 * 1024;
  const fail = m => { throw new Error("Transport69a1: " + m); };
  const integer = (n, name, max) => {
    if (!Number.isSafeInteger(n) || n < 0 || n > max) fail("invalid " + name);
    return n;
  };
  const bytes = x => {
    if (!(x instanceof Uint8Array) || x.length > HARD) fail("expected bounded Uint8Array");
    return x;
  };
  function utf8(s, maxBytes = 64 * 1024 * 1024) {
    if (typeof s !== "string") fail("expected string");
    integer(maxBytes, "maxBytes", HARD);
    let n = 0;
    for (const ch of s) {
      const c = ch.codePointAt(0);
      if (c >= 0xd800 && c <= 0xdfff) fail("unpaired UTF-16 surrogate");
      n += c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
      if (n > maxBytes) fail("UTF-8 size exceeds bound");
    }
    const out = new Uint8Array(n);
    let i = 0;
    for (const ch of s) {
      const c = ch.codePointAt(0);
      if (c < 0x80) out[i++] = c;
      else if (c < 0x800) {
        out[i++] = 0xc0 | (c >>> 6); out[i++] = 0x80 | (c & 63);
      } else if (c < 0x10000) {
        out[i++] = 0xe0 | (c >>> 12); out[i++] = 0x80 | ((c >>> 6) & 63);
        out[i++] = 0x80 | (c & 63);
      } else {
        out[i++] = 0xf0 | (c >>> 18); out[i++] = 0x80 | ((c >>> 12) & 63);
        out[i++] = 0x80 | ((c >>> 6) & 63); out[i++] = 0x80 | (c & 63);
      }
    }
    return out;
  }
  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const lookup = new Int16Array(128).fill(-1);
  for (let i = 0; i < alphabet.length; i++) lookup[alphabet.charCodeAt(i)] = i;
  function decodeBase64(s, maxBytes = 64 * 1024 * 1024) {
    if (typeof s !== "string") fail("base64 must be a string");
    integer(maxBytes, "maxBytes", HARD);
    if (s.length % 4 !== 0 || s.length > 4 * Math.ceil(maxBytes / 3)) fail("base64 length");
    if (s.length === 0) return new Uint8Array(0);
    const pad = s.endsWith("==") ? 2 : s.endsWith("=") ? 1 : 0;
    const end = s.length - pad, n = s.length / 4 * 3 - pad;
    if (n > maxBytes) fail("decoded size exceeds bound");
    for (let i = 0; i < end; i++) {
      const c = s.charCodeAt(i);
      if (c >= 128 || lookup[c] < 0) fail("invalid base64 alphabet or padding");
    }
    if (pad === 2 && (lookup[s.charCodeAt(s.length - 3)] & 15) !== 0) fail("noncanonical base64 pad bits");
    if (pad === 1 && (lookup[s.charCodeAt(s.length - 2)] & 3) !== 0) fail("noncanonical base64 pad bits");
    const out = new Uint8Array(n);
    let j = 0;
    for (let i = 0; i < s.length; i += 4) {
      const a = lookup[s.charCodeAt(i)], b = lookup[s.charCodeAt(i + 1)];
      const c = i + 2 < end ? lookup[s.charCodeAt(i + 2)] : 0;
      const d = i + 3 < end ? lookup[s.charCodeAt(i + 3)] : 0;
      out[j++] = (a << 2) | (b >>> 4);
      if (j < n) out[j++] = ((b & 15) << 4) | (c >>> 2);
      if (j < n) out[j++] = ((c & 3) << 6) | d;
    }
    return out;
  }
  function padded(input) {
    const b = bytes(input), n = b.length;
    const out = new Uint8Array(Math.ceil((n + 9) / 64) * 64);
    out.set(b); out[n] = 128;
    const lo = (n * 8) >>> 0, hi = Math.floor(n / 0x20000000) >>> 0;
    for (let i = 0; i < 4; i++) {
      out[out.length - 8 + i] = hi >>> (24 - 8 * i);
      out[out.length - 4 + i] = lo >>> (24 - 8 * i);
    }
    return out;
  }
  const word = (b, i) => ((b[i] << 24) | (b[i + 1] << 16) | (b[i + 2] << 8) | b[i + 3]) >>> 0;
  const hex = h => Array.from(h, x => (x >>> 0).toString(16).padStart(8, "0")).join("");
  const rr = (x, n) => (x >>> n) | (x << (32 - n));
  const rl = (x, n) => (x << n) | (x >>> (32 - n));
  const K = [
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
  ];
  function sha256(input) {
    const b = padded(input), w = new Uint32Array(64);
    const h = new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]);
    for (let off = 0; off < b.length; off += 64) {
      for (let i = 0; i < 16; i++) w[i] = word(b, off + 4 * i);
      for (let i = 16; i < 64; i++) {
        const x = w[i - 15], y = w[i - 2];
        w[i] = (w[i - 16] + (rr(x,7) ^ rr(x,18) ^ (x >>> 3)) + w[i - 7] + (rr(y,17) ^ rr(y,19) ^ (y >>> 10))) >>> 0;
      }
      let [a,c,d,e,f,g,j,k] = h;
      for (let i = 0; i < 64; i++) {
        const t1 = (k + (rr(f,6) ^ rr(f,11) ^ rr(f,25)) + ((f & g) ^ (~f & j)) + K[i] + w[i]) >>> 0;
        const t2 = ((rr(a,2) ^ rr(a,13) ^ rr(a,22)) + ((a & c) ^ (a & d) ^ (c & d))) >>> 0;
        k=j; j=g; g=f; f=(e+t1)>>>0; e=d; d=c; c=a; a=(t1+t2)>>>0;
      }
      const v = [a,c,d,e,f,g,j,k];
      for (let i = 0; i < 8; i++) h[i] = (h[i] + v[i]) >>> 0;
    }
    return hex(h);
  }
  function sha1(input) {
    const b = padded(input), w = new Uint32Array(80);
    const h = new Uint32Array([0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]);
    for (let off = 0; off < b.length; off += 64) {
      for (let i = 0; i < 16; i++) w[i] = word(b, off + 4 * i);
      for (let i = 16; i < 80; i++) w[i] = rl(w[i-3] ^ w[i-8] ^ w[i-14] ^ w[i-16], 1) >>> 0;
      let [a,c,d,e,f] = h;
      for (let i = 0; i < 80; i++) {
        const q = i < 20 ? ((c & d) | (~c & e)) : i < 40 ? (c ^ d ^ e) : i < 60 ? ((c & d) | (c & e) | (d & e)) : (c ^ d ^ e);
        const k = i < 20 ? 0x5a827999 : i < 40 ? 0x6ed9eba1 : i < 60 ? 0x8f1bbcdc : 0xca62c1d6;
        const t = (rl(a,5) + q + f + k + w[i]) >>> 0;
        f=e; e=d; d=rl(c,30)>>>0; c=a; a=t;
      }
      const v = [a,c,d,e,f];
      for (let i = 0; i < 5; i++) h[i] = (h[i] + v[i]) >>> 0;
    }
    return hex(h);
  }
  function gitBlobSha1(input) {
    const b = bytes(input), header = utf8("blob " + b.length + "\0", 64);
    if (b.length + header.length > HARD) fail("Git object exceeds bound");
    const joined = new Uint8Array(header.length + b.length);
    joined.set(header); joined.set(b, header.length);
    return sha1(joined);
  }
  function assemble(chunks, manifest, limits = {}) {
    if (!Array.isArray(chunks) || !manifest || typeof manifest !== "object") fail("invalid chunks or manifest");
    const maxCount = integer(limits.maxCount === undefined ? 4096 : limits.maxCount, "maxCount", 1000000);
    const maxBytes = integer(limits.maxBytes === undefined ? 64 * 1024 * 1024 : limits.maxBytes, "maxBytes", HARD - 64);
    const maxChunkChars = integer(limits.maxChunkChars === undefined ? Math.min(1024 * 1024, 4 * Math.ceil(maxBytes / 3)) : limits.maxChunkChars, "maxChunkChars", 4 * Math.ceil(maxBytes / 3));
    const count = integer(manifest.count, "manifest.count", maxCount);
    const size = integer(manifest.bytes, "manifest.bytes", maxBytes);
    if (count < 1 || chunks.length !== count) fail("chunk count mismatch");
    if (typeof manifest.sha256 !== "string" || !/^[0-9a-f]{64}$/.test(manifest.sha256)) fail("invalid expected SHA-256");
    if (manifest.gitBlobSha1 !== undefined && (typeof manifest.gitBlobSha1 !== "string" || !/^[0-9a-f]{40}$/.test(manifest.gitBlobSha1))) fail("invalid expected Git SHA-1");
    const ordered = new Array(count), expectedChars = 4 * Math.ceil(size / 3);
    let chars = 0;
    for (const chunk of chunks) {
      if (!chunk || typeof chunk !== "object" || chunk.count !== count) fail("per-chunk count mismatch");
      const i = integer(chunk.index, "chunk.index", count - 1);
      if (ordered[i] !== undefined) fail("duplicate chunk index");
      if (typeof chunk.base64 !== "string" || chunk.base64.length > maxChunkChars) fail("chunk size or type");
      chars += chunk.base64.length;
      if (chars > expectedChars) fail("encoded size exceeds manifest");
      ordered[i] = chunk.base64;
    }
    for (let i = 0; i < count; i++) if (ordered[i] === undefined) fail("missing chunk index");
    if (chars !== expectedChars) fail("encoded size mismatch");
    const base64 = ordered.join(""), decoded = decodeBase64(base64, maxBytes);
    if (decoded.length !== size) fail("decoded size mismatch");
    const digest = sha256(decoded);
    if (digest !== manifest.sha256) fail("SHA-256 mismatch");
    const git = gitBlobSha1(decoded);
    if (manifest.gitBlobSha1 !== undefined && git !== manifest.gitBlobSha1) fail("Git blob SHA-1 mismatch");
    return Object.freeze({base64, bytes: decoded, byteLength: decoded.length, sha256: digest, gitBlobSha1: git, count});
  }
  return Object.freeze({utf8, decodeBase64, sha256, sha1, gitBlobSha1, assemble});
})();