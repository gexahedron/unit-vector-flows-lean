#!/usr/bin/env python3
"""Read original inherited receipts only; never execute a compiler or cache client."""
from pathlib import Path
import collections
import gzip
import hashlib
import json
import subprocess

if not __debug__:
    raise RuntimeError("Receipt verification requires assertions")

BASE = Path(__file__).resolve().parent
RAW = BASE / "raw-receipts"
HEAD = "7afb324518f43bec6f66dd2b96c7b1e8c15a630d"
GIT = "/tmp/relative-universal-f0de/build-monitor-source-5cd73.git"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PACKED = "334f8fde35ac0d1c5c0c4d0267b9637b7a1f2f2eea5aea5e0e34e35af0e8a3bc"
UNPACKED = "f4a91fec351b27458e3da1d4783110671e52ac5c9e704256cf0c5446804106f8"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".ilean")

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def obj(name):
    return json.loads((RAW / name).read_bytes())

def canonical(path):
    if "/.lake/packages/" in path and path.endswith(".lean"):
        return "package-source/" + path.split("/.lake/packages/", 1)[1]
    if "/src/lean/" in path:
        return "compiler-source/" + path.split("/src/lean/", 1)[1]
    if "/lib/lean/" in path:
        return "binary/" + path.split("/lib/lean/", 1)[1]
    if "/JainFirst/" in path:
        return "project-source/JainFirst/" + path.split("/JainFirst/", 1)[1]
    if Path(path).name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        return "configuration/" + Path(path).name
    raise ValueError("Unrecognized receipt path: " + path)

def insert_checked(target, key, checksum):
    assert key not in target or target[key] == checksum, key
    target[key] = checksum

packed = (RAW / "accepted-baseline-receipts.json.gz").read_bytes()
assert digest(packed) == PACKED and len(packed) == 8934737
with gzip.open(RAW / "accepted-baseline-receipts.json.gz", "rb") as stream:
    data = stream.read(128 * 1024 * 1024 + 1)
    assert len(data) <= 128 * 1024 * 1024
assert len(data) == 68069891 and digest(data) == UNPACKED
baseline = json.loads(data)
del data, packed
classification = obj("dependency-classification.json")
qualification = obj("inherited-qualification.json")
selection = obj("checkpoint-selection.json")
bootstrap = obj("external-bootstrap.json")
fingerprints = json.loads((BASE / "archive-file-sha256.json").read_bytes())
inherited = set(classification["inherited"])
assert len(inherited) == 2437
qualified = {}
for path, checksum in qualification["checked_inputs"].items():
    insert_checked(qualified, canonical(path), checksum)

expected_inputs, wanted, external, receipts = {}, {}, {}, {}
original_log_bytes = 0
warning_counts = collections.Counter()
for module in sorted(inherited):
    row = baseline["files"]["receipts/" + module + ".json"]
    raw = row["text"].encode()
    assert len(raw) == row["bytes"] and digest(raw) == row["sha256"], module
    receipt = json.loads(raw)
    assert receipt["module"] == module
    assert type(receipt["exit_code"]) is int and receipt["exit_code"] == 0
    assert receipt["stable"] is True and receipt["all_six_artifacts"] is True
    assert receipt["source_and_imports_before"] == receipt["source_and_imports_after"]
    assert receipt["compilerDistribution"]["lean_binary_sha256"] == COMPILER
    assert type(receipt["warningAsError"]) is bool
    assert receipt["warningAsError"] is qualification["original_warning_as_error"][module]
    warning_counts[str(receipt["warningAsError"])] += 1
    log = baseline["files"]["logs/" + module + ".log"]
    log_bytes = log["text"].encode()
    assert len(log_bytes) == log["bytes"] and digest(log_bytes) == log["sha256"]
    assert log["sha256"] == receipt["log_sha256"]
    original_log_bytes += len(log_bytes)
    assert baseline["sources_and_imports"][module]["source_sha256"] == classification["source_sha256"][module]
    source_key = "project-source/" + module.replace(".", "/") + ".lean"
    assert qualified[source_key] == classification["source_sha256"][module]
    for path, checksum in (receipt["source_and_imports_before"] | receipt["artifacts"]).items():
        key = canonical(path)
        assert qualified[key] == checksum, (module, key)
        insert_checked(expected_inputs, key, checksum)
    for suffix in SUFFIXES:
        relative = module.replace(".", "/") + suffix
        matches = [value for path, value in receipt["artifacts"].items()
                   if path.endswith("/lib/lean/" + relative)]
        assert len(matches) == 1, relative
        insert_checked(wanted, relative, matches[0])
    for path, checksum in receipt["source_and_imports_before"].items():
        if "/.lake/packages/" in path and "/lib/lean/" in path:
            insert_checked(external, path.split("/lib/lean/", 1)[1], checksum)
    receipts[module] = receipt

assert expected_inputs == qualified
assert len(wanted) == 14622 and len(external) == 6318
assert selection["missing"] == [] and selection["staged"] == wanted
dependency_bindings = 0
for module, receipt in receipts.items():
    for path, checksum in receipt["source_and_imports_before"].items():
        marker = "/.lake/build/lib/lean/JainFirst/"
        if marker in path and "/.lake/packages/" not in path:
            relative = "JainFirst/" + path.split(marker, 1)[1]
            assert wanted[relative] == checksum, (module, relative)
            dependency_bindings += 1
for relative, checksum in external.items():
    assert qualified["binary/" + relative] == checksum, relative

manifest = json.loads(subprocess.check_output(
    ["git", "--git-dir=" + GIT, "show", HEAD + ":lake-manifest.json"]))
locked_packages = {row["name"]: row["rev"] for row in manifest["packages"]}
assert all(row["type"] == "git" for row in manifest["packages"])
assert bootstrap["packages"] == locked_packages and len(locked_packages) == 10
assert bootstrap["proof_build_fallback"] is False
assert len(bootstrap["commands"]) == 3
log_names = ["mathlib-cache.log", "tauceti-cache-0.log", "tauceti-cache-1.log"]
for row, name in zip(bootstrap["commands"], log_names):
    assert type(row["exit_code"]) is int and row["exit_code"] == 0
    assert row["log_sha256"] == fingerprints["evidence/" + name]
assert "--no-build" in bootstrap["commands"][2]["command"]

result = {
    "schema": "relative-universal-original-cohort-receipt-readback-v1",
    "proof_acceptance": False,
    "source_commit": HEAD,
    "accepted_baseline_compressed_bytes": 8934737,
    "accepted_baseline_compressed_sha256": PACKED,
    "accepted_baseline_raw_bytes": 68069891,
    "accepted_baseline_raw_sha256": UNPACKED,
    "inherited_original_success_receipts_verified": len(receipts),
    "original_complete_logs_verified": len(receipts),
    "original_complete_log_bytes": original_log_bytes,
    "compiler_sha256_in_every_original_receipt": COMPILER,
    "warning_as_error_distribution": dict(warning_counts),
    "unique_original_input_and_output_bindings_matched_to_qualification": len(expected_inputs),
    "all_original_dependency_output_bindings_coherent": dependency_bindings,
    "all_six_original_outputs_per_inherited_module": len(wanted),
    "all_expected_outputs_matched_producer_staging": True,
    "original_external_binary_bindings_matched_qualification": len(external),
    "locked_package_revisions_matched": locked_packages,
    "official_cache_restore_commands_passed_with_original_log_hashes": 3,
    "project_or_external_cold_build_fallback": False,
    "reader_sha256": digest(Path(__file__).read_bytes()),
    "limitation": "This verifies complete original source/compiler/import/output receipts and their agreement with the current producer's physical qualification and staging receipts. Borrowed compiler/library/binary files are absent locally and were not physically rehashed again. Current inherited source bytes were independently rehashed by the separate cache-source readback. No local Lean process ran. Mathematical acceptance is a separate referee decision.",
}
(BASE / "original-cohort-receipt-readback.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps(result, indent=2))
