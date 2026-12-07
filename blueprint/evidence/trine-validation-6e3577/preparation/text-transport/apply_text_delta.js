(function applyTextDelta(before, delta, sha256Utf8, expectedPath) {
  "use strict";
  const fail = message => { throw new Error(message); };
  const own = (object, key) => Object.prototype.hasOwnProperty.call(object, key);
  if (typeof before !== "string" || typeof sha256Utf8 !== "function") fail("Invalid baseline or SHA256 function");
  if (delta === null || typeof delta !== "object" || Array.isArray(delta)) fail("Malformed delta object");
  const required = ["schema", "tokenizer", "base_sha256", "result_sha256", "base_tokens", "edits"];
  const allowed = new Set([...required, "path"]);
  if (!required.every(key => own(delta, key)) || Object.keys(delta).some(key => !allowed.has(key))) fail("Malformed delta fields");
  if (delta.schema !== "trine-text-delta-v1") fail("Unsupported delta schema");
  if (delta.tokenizer !== "ascii-json-delimiters-v1") fail("Unsupported delta tokenizer");
  for (const key of ["base_sha256", "result_sha256"]) {
    if (typeof delta[key] !== "string" || !/^[0-9a-f]{64}$/.test(delta[key])) fail("Malformed " + key);
  }
  if (!Number.isSafeInteger(delta.base_tokens) || delta.base_tokens < 1) fail("Malformed baseline token count");
  if (!Array.isArray(delta.edits)) fail("Malformed edit list");
  if (own(delta, "path")) {
    const path = delta.path;
    if (typeof path !== "string" || path.length === 0 || path.includes("\\") || /[\u0000-\u001f\u007f]/.test(path) ||
        path.split("/").some(part => part === "" || part === "." || part === "..")) fail("Unsafe delta repository path");
    if (typeof expectedPath !== "string" || path !== expectedPath) fail("Delta path mismatch or missing expected path");
  } else if (expectedPath !== undefined) {
    fail("Expected path is absent from delta");
  }
  if (sha256Utf8(before) !== delta.base_sha256) fail("Baseline SHA256 mismatch");

  // Exactly text_delta.py's split after comma/LF/curly/square delimiters, with
  // its final empty token removed. Empty input remains one empty token. ASCII
  // split boundaries cannot divide an astral Unicode character.
  const left = [];
  let start = 0;
  for (let i = 0; i < before.length; i++) {
    const c = before.charCodeAt(i);
    if (c === 44 || c === 10 || c === 123 || c === 125 || c === 91 || c === 93) {
      left.push(before.slice(start, i + 1)); start = i + 1;
    }
  }
  if (start < before.length || left.length === 0) left.push(before.slice(start));
  if (left.length !== delta.base_tokens) fail("Baseline token count mismatch");

  const pieces = [];
  let cursor = 0;
  for (let k = 0; k < delta.edits.length; k++) {
    const edit = delta.edits[k];
    if (!Array.isArray(edit) || edit.length !== 3) fail("Malformed edit " + k);
    const [i, j, replacement] = edit;
    if (!Number.isSafeInteger(i) || !Number.isSafeInteger(j) || !(cursor <= i && i <= j && j <= left.length)) {
      fail("Invalid or nonmonotone bounds at edit " + k);
    }
    if (typeof replacement !== "string") fail("Non-string replacement at edit " + k);
    // Validate each replacement independently, so separate malformed UTF-16
    // fragments cannot silently combine into a scalar across edit boundaries.
    for (let n = 0; n < replacement.length; n++) {
      const c = replacement.charCodeAt(n);
      if (c >= 0xd800 && c <= 0xdbff) {
        const d = replacement.charCodeAt(++n);
        if (!(d >= 0xdc00 && d <= 0xdfff)) fail("Invalid UTF-16 surrogate in replacement " + k);
      } else if (c >= 0xdc00 && c <= 0xdfff) {
        fail("Invalid UTF-16 surrogate in replacement " + k);
      }
    }
    pieces.push(left.slice(cursor, i).join(""), replacement);
    cursor = j;
  }
  pieces.push(left.slice(cursor).join(""));
  const result = pieces.join("");
  if (sha256Utf8(result) !== delta.result_sha256) fail("Result SHA256 mismatch");
  return result;
})
