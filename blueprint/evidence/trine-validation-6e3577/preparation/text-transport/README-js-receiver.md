# Persistent pure-JavaScript text-delta receiver

These two small source files reconstruct exact generated text from packets produced by the unchanged `text_delta.py`. They survive a functions-store reset and use no Node, browser, crypto, text-encoding, filesystem or network APIs. Each file is a parenthesized function expression, so evaluating its reviewed source returns a function without changing global state.

| Implementation | SHA256 |
| --- | --- |
| `sha256_utf8.js` | `94b58d852e1d486cbc41439b4265d4dcea8e0a590cbaaaec4b3318a583849222` |
| `apply_text_delta.js` | `0af6b36828010295238758067cd3143ef5a05799a4f47707c239770b0029329c` |

The frozen Python producer remains SHA256 `68ce8a9e232fe10b097551438fb76e12a6cc1b866594c658717110f56c7b934b`.

## Loading after a reset

Read and verify the exact reviewed `.js` source bytes with the available file tools. Given their source strings `shaSource` and `applySource`:

```javascript
const sha256Utf8 = eval(shaSource);
const applyTextDelta = eval(applySource);

const result = applyTextDelta(
  immutableBaselineText,
  parsedDeltaPacket,
  sha256Utf8,
  "blueprint/index.html"
);
```

`sha256Utf8(text)` accepts a JavaScript string and returns its lowercase UTF-8 SHA256. Its encoder preserves CR/LF, NUL, astral characters, combining characters and BOMs, and rejects unpaired UTF-16 surrogates, matching Python's strict UTF-8 encoding.

`applyTextDelta(before, delta, sha256Utf8, expectedPath)` returns the result only after validating the schema, tokenizer, fields, original hash, token count, edit shapes, safe integer bounds, monotone non-overlap and final hash. It uses exactly the Python producer's ASCII comma/LF/curly/square delimiter boundaries, including its trailing-empty-token rule and one-token empty input. Replacements are independently checked for well-formed Unicode.

When the packet contains `path` (as the producer CLI does), provide the exact expected repository path; traversal, mismatches and a missing expected path are rejected. For a packet generated directly by Python's `delta()` without `path`, omit the fourth argument.

For the existing functions-store naming convention, store **source strings**, not function objects:

```javascript
store("sha256_function", shaSource);
store("apply_text_delta_source", applySource);

// In a later cell, while those stores exist:
const sha256Utf8 = eval(load("sha256_function"));
const applyTextDelta = eval(load("apply_text_delta_source"));
```

After another reset, reload the files. The SHA256 function is explicitly passed to the receiver, so there is no hidden global dependency. Fetch the immutable baseline as exact UTF-8 text; do not normalize newlines or Unicode. The receiver performs no write or publication. Only the verified result should be passed to the separately authorized GitHub operation; print its hash or a small summary instead of its full body.

## Verification performed

`python3 -B test_text_delta_js.py` invokes the two implementations in an isolated V8 realm with Node/host APIs absent. Node is only the test harness. Results recorded in `text_delta_js_verification.json`:

- 17 hashes matched Python `hashlib`, including empty/standard vectors, SHA256 padding boundaries, a million-character input, NUL, CRLF, BOM, combining marks and astral Unicode.
- 10 small deltas from the actual frozen Python producer reconstructed the exact intended strings, covering empty input/output, trailing delimiters, CRLF and Unicode.
- 29 malformed inputs were refused, including wrong schema/tokenizer/hash/count, missing or extra fields, fractional/unsafe/negative/reversed/out-of-order/overlapping bounds, wrong replacement types, malformed surrogates and path mismatches.
- The actual **4,340,854-byte** published `blueprint/index.html` at baseline `e097fe1a06337aacb53f999801ffe114b7fec07a` was read without modification. One `meta.generated` field was changed **only in memory** to an explicit fixture marker. Its **361-byte** Python delta reconstructed the exact result across **99,719 tokens**, with a matching Python SHA256. No changed index was saved or published.

That actual-index fixture has base SHA256 `1cbec441efbf45dddc99cfe00d8fe5a7e3e0acac7951dcdf1f76acb1a43dd49e` and result SHA256 `1e54bf8c33b2b4d540c78ce1402b65d333d9f19fa007d63dac33a73e01f187a4`. Its packet, `index-one-field-fixture.delta.json`, is a transport test only. Both the actual baseline and existing Python producer were checked unchanged after the test. No proof, status, or GitHub changes occurred.
