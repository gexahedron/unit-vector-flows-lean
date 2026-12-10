#!/usr/bin/env python3
"""Pack eight already independently accepted local text outputs, without writes to Git.

This utility performs byte preservation and transport preparation only. It does
not produce, replace or independently justify a mathematical/generated-diff
acceptance. It requires the actual independent review and its exact eight-file
byte inventory, and the actual accepted evidence bindings. No token or network
is used. It leaves the transport controller's unset publication pin unchanged.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import pathlib
import re


SOURCE = pathlib.Path(__file__).resolve().with_name("publish_continuation_metadata_text_4f58.py")
spec = importlib.util.spec_from_file_location("metadata_text_transport", SOURCE)
transport = importlib.util.module_from_spec(spec)
spec.loader.exec_module(transport)


def encoded(value) -> bytes:
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def digest_record(path: str, raw: bytes) -> dict:
    return {"path": path, "bytes": len(raw), "sha256": transport.sha256(raw),
            "gitBlobSha1": transport.git_blob_sha1(raw)}


def utf8_parts(raw: bytes) -> list[bytes]:
    """Keep exact bytes; split on a nearby newline or a UTF-8 boundary only."""
    raw.decode("utf-8")
    result = []
    start = 0
    while start < len(raw):
        end = min(start + transport.MAX_PART_BYTES, len(raw))
        if end < len(raw):
            newline = raw.rfind(b"\n", start + transport.MAX_PART_BYTES * 3 // 4, end)
            if newline >= 0:
                end = newline + 1
            else:
                # A valid UTF-8 sequence crosses at most three trailing bytes.
                while raw[end] & 0xC0 == 0x80:
                    end -= 1
        part = raw[start:end]
        part.decode("utf-8")
        transport.require(0 < len(part) <= transport.MAX_PART_BYTES,
                          "Invalid plain UTF-8 part size")
        result.append(part)
        start = end
    transport.require(b"".join(result) == raw, "Packing changed reviewed bytes")
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=pathlib.Path)
    parser.add_argument("--accepted-bindings", required=True, type=pathlib.Path)
    parser.add_argument("--generated-diff-review", required=True, type=pathlib.Path)
    parser.add_argument("--accepted-evidence-commit", required=True)
    parser.add_argument("--out", required=True, type=pathlib.Path)
    args = parser.parse_args()
    transport.require(args.repo.is_dir() and not args.out.exists() and
                      not args.out.resolve().is_relative_to(args.repo.resolve()),
                      "Use a fresh transport directory outside the reviewed repository")
    transport.require(transport.hex_hash(args.accepted_evidence_commit, 40),
                      "Invalid accepted evidence commit")
    bindings_raw = args.accepted_bindings.read_bytes()
    bindings = transport.json_object(bindings_raw)
    transport.require(bindings.get("schema") == "continuation-local-fullness-accepted-bindings/v1" and
                      bindings.get("acceptanceStatus") == "accepted" and
                      bindings.get("proofSourceCommit") == transport.PROOF_COMMIT and
                      transport.hex_hash(bindings.get("publicationBaseCommit"), 40),
                      "Expected actual accepted bindings for the unchanged proof")
    records = bindings.get("records")
    transport.require(isinstance(records, dict) and set(records) == {
        "verification", "strictGate", "audit", "contractReview", "evidenceReview", "integrationReview"} and
        all(isinstance(record, dict) and record.get("result") == "accepted" and
            transport.hex_hash(record.get("sha256"), 64) for record in records.values()),
        "Missing actual six accepted evidence bindings")
    for key in ("evidenceCommit", "acceptedEvidenceCommit"):
        if key in bindings:
            transport.require(bindings[key] == args.accepted_evidence_commit,
                              "Accepted evidence commit disagrees with bindings")
    review_raw = args.generated_diff_review.read_bytes()
    review = transport.json_object(review_raw)
    transport.require(review.get("proofSourceCommit") == transport.PROOF_COMMIT and
                      review.get("publicationBaseCommit") == bindings["publicationBaseCommit"] and
                      review.get("acceptedEvidenceCommit") == args.accepted_evidence_commit and
                      review.get("acceptedBindingsSha256") == transport.sha256(bindings_raw),
                      "Independent output review and actual evidence bindings disagree")
    reviewed = review.get("reviewedFiles")
    transport.require(review.get("result") == "accepted" and isinstance(reviewed, list) and
                      len(reviewed) == 8 and
                      all(isinstance(record, dict) and set(record) == {
                          "path", "bytes", "sha256", "gitBlobSha1"} for record in reviewed),
                      "Expected the actual independent accepted eight-output byte review")
    by_path = {record["path"]: record for record in reviewed}
    transport.require(len(by_path) == 8 and set(by_path) == set(transport.OUTPUT_PATHS),
                      "Independent review must cover exactly the eight fixed outputs")
    manifest = {
        "schema": "continuation-local-fullness-reviewed-metadata-text/v1",
        "scope": "Exact eight locally generated and independently reviewed blueprint outputs",
        "proofSourceCommit": transport.PROOF_COMMIT,
        "publicationBaseCommit": bindings["publicationBaseCommit"],
        "acceptedEvidenceCommit": args.accepted_evidence_commit,
        "acceptedBindingsSha256": transport.sha256(bindings_raw),
        "generatedDiffReviewSha256": transport.sha256(review_raw),
        "files": [],
    }
    planned_parts = []
    for number, path in enumerate(transport.OUTPUT_PATHS, 1):
        local = args.repo / path
        transport.require(local.is_file() and not local.is_symlink() and
                          local.resolve().is_relative_to(args.repo.resolve()),
                          "Invalid actual reviewed output path")
        raw = local.read_bytes()
        transport.verified_text(raw, by_path[path], transport.MAX_FILE_BYTES)
        if path.endswith(".json"):
            transport.json_object(raw)
        record = digest_record(path, raw)
        record["parts"] = []
        for index, part in enumerate(utf8_parts(raw), 1):
            part_path = transport.PARTS_PREFIX + f"{number:02d}/part-{index:04d}.txt"
            part_record = digest_record(part_path, part)
            record["parts"].append(part_record)
            planned_parts.append((part_path, part))
        manifest["files"].append(record)
    transport.require(len(planned_parts) <= transport.MAX_TOTAL_PARTS and
                      sum(record["bytes"] for record in manifest["files"]) <= transport.MAX_TOTAL_BYTES,
                      "Actual reviewed selection exceeds transport bounds")
    manifest_raw = encoded(manifest)
    transport.require(len(manifest_raw) <= transport.MAX_MANIFEST_BYTES,
                      "Actual manifest exceeds its fixed byte bound")
    # Everything above is verified before any local part is written.
    args.out.mkdir(parents=True)
    for path, raw in planned_parts + [(transport.MANIFEST_PATH, manifest_raw)]:
        destination = args.out / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as stream:
            stream.write(raw)
    for record in manifest["files"]:
        joined = b"".join((args.out / part["path"]).read_bytes() for part in record["parts"])
        transport.verified_text(joined, record, transport.MAX_FILE_BYTES)
    receipt = {
        "schema": "continuation-local-fullness-local-reviewed-text-packing/v1",
        "result": "exact-reviewed-bytes-packed",
        "scope": "Local byte transport preparation only; not a new mathematical or generated-diff acceptance",
        "sourceSha256": hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        "transportSourceSha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "manifest": digest_record(transport.MANIFEST_PATH, manifest_raw),
        "generatedDiffReviewSha256": manifest["generatedDiffReviewSha256"],
        "acceptedBindingsSha256": manifest["acceptedBindingsSha256"],
        "files": 8, "parts": len(planned_parts),
        "bytes": sum(record["bytes"] for record in manifest["files"]),
        "remoteWrites": 0, "authenticationTokensRead": 0,
        "controllerPinChanged": False,
    }
    (args.out / "local-packing-receipt.json").write_bytes(encoded(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
