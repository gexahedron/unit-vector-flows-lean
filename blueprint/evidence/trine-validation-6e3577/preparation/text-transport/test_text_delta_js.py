#!/usr/bin/env python3
"""Verify pure JavaScript receivers in an isolated V8 realm against Python.

Node supplies only the test harness/VM. The two implementation .js files have
no Node or host APIs. The real baseline and Python producer remain read-only;
the one-field result exists only in memory. Only small test receipts are saved.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
PYTHON_SHA256 = "68ce8a9e232fe10b097551438fb76e12a6cc1b866594c658717110f56c7b934b"
BASELINE = Path("/tmp/trine_blueprint_e097fe1_6e3577/snapshot-provenance/published/blueprint/index.html")
BASELINE_SHA256 = "1cbec441efbf45dddc99cfe00d8fe5a7e3e0acac7951dcdf1f76acb1a43dd49e"

HARNESS = r'''
"use strict";
const fs = require("fs"), vm = require("vm");
const input = JSON.parse(fs.readFileSync(0, "utf8"));
const context = vm.createContext({}, {codeGeneration: {strings: false, wasm: false}});
for (const name of ["require", "Buffer", "process", "TextEncoder", "TextDecoder", "crypto"]) {
  if (vm.runInContext("typeof " + name, context) !== "undefined") throw new Error("Unexpected VM host API: " + name);
}
const sha256Utf8 = vm.runInContext(input.sha_source, context, {filename: "sha256_utf8.js"});
const applyTextDelta = vm.runInContext(input.apply_source, context, {filename: "apply_text_delta.js"});
const must = (ok, message) => { if (!ok) throw new Error(message); };
let hashes = 0, roundTrips = 0, refusals = 0;
for (const item of input.hash_vectors) {
  must(sha256Utf8(item.text) === item.sha256, "Hash differs from Python: " + item.name); hashes++;
}
for (const item of input.delta_vectors) {
  const after = applyTextDelta(item.before, item.delta, sha256Utf8, item.expected_path);
  must(after === item.after, "Exact UTF-16 text mismatch: " + item.name);
  must(sha256Utf8(after) === item.delta.result_sha256, "Result hash mismatch: " + item.name); roundTrips++;
}
const rejected = (name, fn, message) => {
  let error;
  try { fn(); } catch (e) { error = e; }
  must(error && (!message || String(error.message).includes(message)), "Did not fail closed: " + name);
  refusals++;
};
for (const text of [String.fromCharCode(0xd800), String.fromCharCode(0xdc00), String.fromCharCode(0xd800) + "x"]) {
  rejected("invalid UTF16 hash", () => sha256Utf8(text), "surrogate");
}
const source = input.negative_base.before;
const seed = input.negative_base.delta;
const clone = () => JSON.parse(JSON.stringify(seed));
const mutations = [
  ["schema", d => { d.schema = "other"; }, "schema"],
  ["tokenizer", d => { d.tokenizer = "lines"; }, "tokenizer"],
  ["base hash", d => { d.base_sha256 = "0".repeat(64); }, "Baseline SHA256"],
  ["result hash", d => { d.result_sha256 = "0".repeat(64); }, "Result SHA256"],
  ["malformed hash", d => { d.base_sha256 = "xyz"; }, "Malformed"],
  ["token count", d => { d.base_tokens++; }, "token count"],
  ["fractional count", d => { d.base_tokens = 1.5; }, "token count"],
  ["negative bound", d => { d.edits = [[-1, 0, ""]]; }, "bounds"],
  ["oversized bound", d => { d.edits = [[0, d.base_tokens + 1, ""]]; }, "bounds"],
  ["reversed bound", d => { d.edits = [[1, 0, ""]]; }, "bounds"],
  ["overlapping edits", d => { d.edits = [[0, 2, ""], [1, 1, ""]]; }, "bounds"],
  ["out of order", d => { d.edits = [[2, 2, ""], [1, 1, ""]]; }, "bounds"],
  ["fractional index", d => { d.edits = [[0.5, 1, ""]]; }, "bounds"],
  ["unsafe integer", d => { d.edits = [[0, Number.MAX_SAFE_INTEGER + 1, ""]]; }, "bounds"],
  ["boolean index", d => { d.edits = [[false, 0, ""]]; }, "bounds"],
  ["edit arity", d => { d.edits = [[0, 0, "", "extra"]]; }, "Malformed edit"],
  ["replacement type", d => { d.edits = [[0, 0, {}]]; }, "Non-string"],
  ["replacement surrogate", d => { d.edits = [[0, 0, String.fromCharCode(0xd800)]]; }, "surrogate"],
  ["cross-edit surrogate fragments", d => { d.edits = [[0, 0, String.fromCharCode(0xd800)], [0, 0, String.fromCharCode(0xdc00)]]; }, "surrogate"],
  ["edit list", d => { d.edits = {}; }, "edit list"],
  ["unknown field", d => { d.extra = true; }, "fields"],
  ["missing field", d => { delete d.result_sha256; }, "fields"],
  ["missing expected path", d => { d.path = "blueprint/index.html"; }, "path"]
];
for (const [name, edit, message] of mutations) {
  const d = clone(); edit(d);
  rejected(name, () => applyTextDelta(source, d, sha256Utf8), message);
}
const wrongPath = clone(); wrongPath.path = "blueprint/index.html";
rejected("different expected path", () => applyTextDelta(source, wrongPath, sha256Utf8, "blueprint/other.html"), "path");
const unsafePath = clone(); unsafePath.path = "../index.html";
rejected("unsafe repository path", () => applyTextDelta(source, unsafePath, sha256Utf8, "../index.html"), "Unsafe");
rejected("missing packet path", () => applyTextDelta(source, clone(), sha256Utf8, "blueprint/index.html"), "absent");
const large = input.actual_index;
const result = applyTextDelta(large.before, large.delta, sha256Utf8, "blueprint/index.html");
must(result === large.after, "Actual index exact one-field result mismatch");
must(sha256Utf8(result) === large.python_result_sha256, "Actual index differs from Python SHA256");
console.log(JSON.stringify({hashVectorsPassed: hashes, smallRoundTripsPassed: roundTrips,
  negativeCasesRefused: refusals, isolatedV8WithoutHostAPIs: true,
  actualIndex: {exactStringMatch: true, resultSha256: sha256Utf8(result),
    baseTokens: large.delta.base_tokens, edits: large.delta.edits.length}}));
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    producer_path = HERE / "text_delta.py"
    baseline_bytes = BASELINE.read_bytes()
    protected = {str(producer_path): sha(producer_path.read_bytes()), str(BASELINE): sha(baseline_bytes)}
    assert protected[str(producer_path)] == PYTHON_SHA256
    assert protected[str(BASELINE)] == BASELINE_SHA256
    spec = importlib.util.spec_from_file_location("frozen_delta_producer", producer_path)
    producer = importlib.util.module_from_spec(spec); spec.loader.exec_module(producer)
    assert producer.sha256("") == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    assert producer.sha256("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    vectors = [("ascii-" + str(n), "a" * n) for n in [0, 1, 2, 55, 56, 63, 64, 65, 127, 128, 129]]
    vectors += [("abc", "abc"), ("long-standard", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
                ("million-a", "a" * 1000000), ("unicode-crlf", "δ Ελληνικά\r\n🚀𝄞\x00e\u0301\ufeff\U0010ffff"),
                ("unicode-padding", "🚀δ\r\n" * 19), ("line-separators", "a\u2028b\u2029c\r\n")]
    pairs = [("empty", "", ""), ("empty-to-astral", "", "🚀"), ("delimiter-tail", ",", ",x"),
             ("all-delimiters", "{}\r\n[],", "{}🚀\r\n[1],"), ("crlf", "one\r\ntwo\nlast", "one\r\nsecond\nlast\n"),
             ("whole-token", "δ🚀 plain", "other𝄞 plain"), ("delete-all", "{}\r\n[]", ""),
             ("final-lf", "{}\n", "{}\n\n"), ("unchanged", "one,\n", "one,\n"),
             ("bom-and-nul", "\ufeffa,\x00b\r\n", "\ufeffa,\x00β🚀\r\n")]
    delta_vectors = [{"name": name, "before": before, "after": after, "delta": producer.delta(before, after)}
                     for name, before, after in pairs]
    negative_before = '{"a":1,"b":2}\r\n'
    before = baseline_bytes.decode("utf-8")
    after, changed_fields = re.subn(r'("generated": )"[^"]*"',
                                   lambda m: m.group(1) + json.dumps("TRANSPORT_FIXTURE_ONLY_🚀", ensure_ascii=False), before)
    assert changed_fields == 1
    actual_delta = producer.delta(before, after); actual_delta["path"] = "blueprint/index.html"
    payload = {"sha_source": (HERE / "sha256_utf8.js").read_bytes().decode("utf-8"),
               "apply_source": (HERE / "apply_text_delta.js").read_bytes().decode("utf-8"),
               "hash_vectors": [{"name": name, "text": text, "sha256": producer.sha256(text)} for name, text in vectors],
               "delta_vectors": delta_vectors,
               "negative_base": {"before": negative_before, "delta": producer.delta(negative_before, negative_before.replace('"a":1', '"a":3'))},
               "actual_index": {"before": before, "after": after, "delta": actual_delta, "python_result_sha256": producer.sha256(after)}}
    node = shutil.which("node"); assert node, "A V8 test runtime is required"
    start = time.monotonic()
    run = subprocess.run([node, "-e", HARNESS], input=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
    assert run.returncode == 0, run.stderr.decode("utf-8")[:12000]
    result = json.loads(run.stdout)
    assert result["actualIndex"]["resultSha256"] == producer.sha256(after)
    assert protected == {name: sha(Path(name).read_bytes()) for name in protected}
    delta_bytes = (json.dumps(actual_delta, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")
    # Only the small transport packet is saved, never the modified index.
    (HERE / "index-one-field-fixture.delta.json").write_bytes(delta_bytes)
    record = {"schema": "pure-js-text-delta-verification/v1", "state": "BOUNDED_TRANSPORT_TESTS_PASS_NO_PUBLICATION",
              "implementationSha256": {name: sha((HERE / name).read_bytes()) for name in ["sha256_utf8.js", "apply_text_delta.js"]},
              "testScriptSha256": sha(Path(__file__).read_bytes()), "pythonProducerSha256": PYTHON_SHA256,
              "runtime": subprocess.check_output([node, "--version"], text=True).strip(),
              "testScope": "Node only hosts an isolated V8 realm. Implementations use no Node, crypto, TextEncoder or host APIs.",
              "results": result, "elapsedRuntimeSeconds": round(time.monotonic() - start, 3),
              "actualIndexFixture": {"baselineCommit": "e097fe1a06337aacb53f999801ffe114b7fec07a", "baselinePath": str(BASELINE),
                  "baseSha256": BASELINE_SHA256, "baseBytes": len(baseline_bytes), "baseTokens": actual_delta["base_tokens"],
                  "changedFields": changed_fields, "field": "meta.generated", "resultSha256": producer.sha256(after),
                  "deltaBytes": len(delta_bytes), "deltaSha256": sha(delta_bytes), "modifiedIndexPersisted": False},
              "protectedFilesUnchanged": protected, "githubWrites": False, "proofOrStatusChanges": False}
    out = HERE / "text_delta_js_verification.json"
    out.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"receipt": str(out), "receiptSha256": sha(out.read_bytes()), "results": result,
                      "actualIndexBytes": len(baseline_bytes), "deltaBytes": len(delta_bytes),
                      "protectedFilesUnchanged": True, "githubWrites": False}))


if __name__ == "__main__":
    main()
