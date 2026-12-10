#!/usr/bin/env python3
"""Preserve complete audit views after the independent evidence verifier passes.

This reads an immutable original artifact and its successful verification report.
It never recompiles Lean, authenticates the provider, or accepts mathematics.
The destination must be new and outside the original artifact. Outputs preserve
the exact audit stdout, every complete type, and every originating definition
body. The index binds each extracted JSON record to its original line and bytes.

Example:
  python3 extract_audit_review.py --artifact-root ORIGINAL \
    --verification-report VERIFIED.json --source-commit FULL_SHA \
    --output-dir NEW_REVIEW_DIRECTORY

Publish the resulting directory with the separate strict receipts, provider
authentication and independent mathematical review. Nonowned binaries are not
read or copied by this tool.
"""
from __future__ import annotations

import argparse
from contextlib import ExitStack
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile


PREFIX = "JainFirst.Unconditional.CylindricalContinuationEnergy"
OWNERS = tuple(PREFIX + "." + name for name in (
    "Core", "Endpoints", "PhysicalArea", "PhysicalAreaRelative",
    "PhysicalAreaSelected", "Bounds", "Paper"))
AUDIT = PREFIX + ".Audit"
MARKER = b"CYLINDRICAL_CONTINUATION_ENERGY_"
VERIFIER_SHA256 = "a63e9d30d395a1c856a739761a1e427ba1dc8407fc4c5a27c2293296689aa1a4"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def hash_stream(stream):
    digest, size = hashlib.sha256(), 0
    while chunk := stream.read(1024 * 1024):
        digest.update(chunk)
        size += len(chunk)
    return {"bytes": size, "sha256": digest.hexdigest()}


def hash_file(path):
    with path.open("rb") as stream:
        return hash_stream(stream)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse_json(raw):
    def nonfinite(value):
        raise ValueError("Nonfinite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=nonfinite)


def rendered_metadata(row, field):
    text = row[field]
    require(type(text) is str, "Missing complete rendered " + field)
    encoded = text.encode("utf-8")
    result = {key: value for key, value in row.items() if key != field}
    result.update({field + "_bytes": len(encoded), field + "_sha256": sha_bytes(encoded)})
    return result


def write_json(path, value):
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, ensure_ascii=False, indent=2, sort_keys=True)
        stream.write("\n")


def extract(root, report_path, source_commit, destination):
    require(not root.is_symlink() and root.is_dir(), "Original artifact must be a real directory")
    require(not report_path.is_symlink() and report_path.is_file(), "Verification report must be a real file")
    require(not destination.is_symlink() and not destination.exists(), "Destination must be new")
    root, report_path, destination = root.resolve(), report_path.resolve(), destination.resolve()
    require(not destination.is_relative_to(root), "Destination must be outside the original artifact")
    require(not destination.exists(), "Destination already exists; preserve earlier review output")
    require(re.fullmatch(r"[0-9a-f]{40}", source_commit), "Expected full source SHA")
    extractor = Path(__file__).resolve()
    extractor_identity = hash_file(extractor)
    verifier = extractor.with_name("verify_evidence.py")
    require(hash_file(verifier)["sha256"] == VERIFIER_SHA256, "Verifier source differs from reviewed pin")
    report_bytes = report_path.read_bytes()
    report_identity = {"bytes": len(report_bytes), "sha256": sha_bytes(report_bytes)}
    report = parse_json(report_bytes)
    require(report["schema"] == "cylindrical-continuation-energy-evidence-verification-f3f9/v1"
            and report["status"] == "verified-scoped-compiler-and-exhaustive-audit-evidence"
            and report["source_commit"] == source_commit
            and report["verifier_sha256"] == VERIFIER_SHA256,
            "A successful exact-source report from the pinned verifier is required")
    require(set(report["fresh_roots"]) == {*OWNERS, AUDIT}
            and report["fresh_owned_output_companions_rehashed"] == 48
            and report["recorded_producer"]["build_outcome"] == "success",
            "Verification report lacks the complete successful fresh-root scope")
    expected = report["audit"]
    require(set(expected["origins"]) == set(OWNERS)
            and len(expected["required_public_full_types"]) == 17
            and expected["total"]["required_public"] == 17,
            "Verification report has the wrong origin or required-head inventory")
    log_relative = "run/logs/" + AUDIT + ".log"
    log = root / log_relative
    require(log.is_file() and all(not path.is_symlink() for path in
            (log, log.parent, log.parent.parent)), "Original audit log is missing or a symlink")
    require(hash_file(log) == report["complete_audit_log"], "Original audit stdout differs from verified bytes")
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = Path(tempfile.mkdtemp(prefix="audit-review-", dir=destination.parent))
    try:
        records = {"axioms": {}, "types": {}, "definition_bodies": {}, "origins": {}}
        required, total, node_count = {}, None, 0
        raw_digest, raw_size = hashlib.sha256(), 0
        payload_digests = {key: hashlib.sha256() for key in ("types", "definition_bodies")}
        payload_sizes = {key: 0 for key in payload_digests}
        compressed_names = {"stdout": "audit.log.gz", "types": "complete-types.jsonl.gz",
                            "definition_bodies": "complete-definition-bodies.jsonl.gz"}
        with ExitStack() as stack:
            compressed = {}
            for key, name in compressed_names.items():
                output = stack.enter_context((temporary / name).open("xb"))
                compressed[key] = stack.enter_context(gzip.GzipFile(
                    filename="", mode="wb", fileobj=output, mtime=0, compresslevel=9))
            with log.open("rb") as stream:
                for line_number, raw in enumerate(stream, 1):
                    location = {"line": line_number, "byte_offset": raw_size,
                                "bytes": len(raw), "sha256": sha_bytes(raw)}
                    raw_digest.update(raw)
                    raw_size += len(raw)
                    compressed["stdout"].write(raw)
                    require(raw.endswith(b"\n"), "Truncated final audit line")
                    if not raw.strip():
                        continue
                    require(total is None and raw.startswith(MARKER), "Unexpected stdout after or outside audit")
                    label, separator, payload = raw[len(MARKER):].partition(b" ")
                    require(separator, "Malformed audit marker")
                    if label == b"EXPR_NODE":
                        node_count += 1
                        continue  # The pinned verifier has checked this exact raw DAG.
                    row = parse_json(payload)
                    if label == b"TOTAL":
                        require(row == expected["total"], "Final audit total differs from verification")
                        total = row
                        continue
                    if label == b"AXIOMS":
                        kind, key, metadata = "axioms", row["name"], row
                        reference = expected["recursive_axioms"]
                    elif label in (b"PUBLIC", b"PRIVATE_TYPE"):
                        kind, key, metadata = "types", row["name"], rendered_metadata(row, "type")
                        reference = expected["types"]
                        if key in expected["required_public_full_types"]:
                            require(row == expected["required_public_full_types"][key], "Required full type differs")
                            required[key] = row
                    elif label == b"DEFINITION":
                        kind, key, metadata = "definition_bodies", row["name"], rendered_metadata(row, "body")
                        reference = expected["definition_bodies"]
                    elif label == b"ORIGIN":
                        kind, key, metadata = "origins", row["module"], row
                        reference = expected["origins"]
                    else:
                        raise ValueError("Unknown audit record: " + repr(label))
                    require(key not in records[kind] and metadata == reference[key], "Repeated or changed audit record: " + key)
                    records[kind][key] = {"marker": label.decode(), "original_stdout": location,
                                          "json_payload_sha256": sha_bytes(payload), "metadata": metadata}
                    if kind in payload_digests:
                        compressed[kind].write(payload)  # Original JSON payload, including its newline.
                        payload_digests[kind].update(payload)
                        payload_sizes[kind] += len(payload)
        for kind, reference in (("axioms", "recursive_axioms"), ("types", "types"),
                                ("definition_bodies", "definition_bodies"), ("origins", "origins")):
            require(set(records[kind]) == set(expected[reference]), "Incomplete extracted inventory: " + kind)
        require(total is not None and node_count == total["expr_dag_nodes"]
                and required == expected["required_public_full_types"], "Incomplete complete-audit extraction")
        raw_identity = {"bytes": raw_size, "sha256": raw_digest.hexdigest()}
        require(raw_identity == report["complete_audit_log"] and hash_file(log) == raw_identity,
                "Original audit changed during extraction")
        require(hash_file(report_path) == report_identity, "Verification report changed during extraction")
        require(hash_file(extractor) == extractor_identity and hash_file(verifier)["sha256"] == VERIFIER_SHA256,
                "Extractor or pinned verifier source changed during extraction")
        uncompressed = {"stdout": raw_identity, **{key: {"bytes": payload_sizes[key],
            "sha256": digest.hexdigest()} for key, digest in payload_digests.items()}}
        for key, name in compressed_names.items():
            with gzip.open(temporary / name, "rb") as stream:
                require(hash_stream(stream) == uncompressed[key], "Compressed output did not round-trip: " + name)
        write_json(temporary / "required-public-types.json", required)
        files = {path.name: hash_file(path) for path in sorted(temporary.iterdir())}
        index = {
            "schema": "cylindrical-continuation-energy-audit-review-extraction-f3f9/v1",
            "status": "extracted-for-independent-review",
            "acceptance": "none; no compilation, provider authentication or mathematical acceptance performed",
            "source_commit": source_commit, "recorded_producer": report["recorded_producer"],
            "verification_report": report_identity, "verifier_sha256": VERIFIER_SHA256,
            "extractor_sha256": extractor_identity["sha256"],
            "original_audit_log": {"path": log_relative, **raw_identity},
            "compression": "gzip with empty filename and mtime=0; exact decompression hashes rechecked",
            "compressed_payloads": {compressed_names[key]: identity for key, identity in uncompressed.items()},
            "counts": total, "expression_dag": expected["expression_dag"],
            "records": records, "files": files,
            "publication_scope": "Exact raw audit, complete public/private types and definition bodies, "
                "and required full types. Strict receipts, provider authentication and independent "
                "mathematical review are separate; no nonowned binaries are included.",
        }
        write_json(temporary / "audit-review-index.json", index)
        index_identity = hash_file(temporary / "audit-review-index.json")
        require(not destination.exists(), "Destination appeared during extraction")
        os.rename(temporary, destination)
        return {"status": index["status"], "acceptance": "none; extraction only",
                "source_commit": source_commit, "output": str(destination),
                "index": index_identity}
    except BaseException:
        shutil.rmtree(temporary, ignore_errors=True)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact-root", type=Path, required=True)
    parser.add_argument("--verification-report", type=Path, required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    result = extract(args.artifact_root, args.verification_report, args.source_commit, args.output_dir)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
