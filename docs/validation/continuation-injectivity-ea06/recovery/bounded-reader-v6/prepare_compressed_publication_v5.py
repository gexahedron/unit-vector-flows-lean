#!/usr/bin/env python3
"""Prepare bounded, lossless local publication payloads for the actual v5 packet.

No network or Git writes occur. The complete compressed raw archive retains
every Audit row and compiler log. Large metadata is preserved as gzip bytes.
The parent must check actual create_blob results before attaching fixed paths.
"""
from __future__ import annotations

import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path
import shutil

RUN = 48474703915
ATTEMPT = 2
CONTROLLER = "6c8aa9aa9fa9ab6875ca314c1234461663f23892"
PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
VERIFIER_SHA = "eb420a69de1e3ba73f1036ff075f1b28fceb450715806ea099bb90a3b807cb7c"
DESTINATION = "docs/validation/continuation-injectivity-ea06/hosted-48474703915-attempt-2/"
PART_BYTES = 192 * 1024
SMALL_LIMIT = 32 * 1024**2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, required=True)
    args = parser.parse_args()
    directory = args.directory.resolve()
    preparer = Path(__file__).resolve()
    preparer_sha = file_digest(preparer)
    paths = {
        "outer_zip": directory / "artifact.zip",
        "archive": directory / "packet/evidence.tar.gz",
        "manifest": directory / "packet/manifest.json",
        "checksum": directory / "packet/evidence.sha256",
        "authority": directory / "acquisition-authority.json",
        "report": directory / "verification-report.json",
        "verifier": directory / "verify_hosted_packet_v5.py",
        "run_api": directory / "run-attempt-api.json",
        "artifacts_api": directory / "artifacts-api.json",
        "invocation": directory / "verification-invocation.json",
    }
    require(all(p.is_file() and not p.is_symlink() for p in paths.values()),
            "Required actual acquisition input is absent or is a symlink")
    before = {name: file_digest(path) for name, path in paths.items()}
    require(before["verifier"] == VERIFIER_SHA, "Frozen v5 source differs")
    require(all(p.stat().st_size <= SMALL_LIMIT for name, p in paths.items()
                if name not in ("outer_zip", "archive")), "Metadata exceeds bounded materialization")
    authority = json.loads(paths["authority"].read_bytes())
    report = json.loads(paths["report"].read_bytes())
    invocation = json.loads(paths["invocation"].read_bytes())
    require(report["schema"] == "jain-ea06-independent-staged-packet-reconciliation/v1"
            and report["review_script_sha256"] == VERIFIER_SHA
            and report["hosted_run"] == RUN and report["attempt"] == ATTEMPT
            and report["proof_commit"] == PROOF and report["controller_commit"] == CONTROLLER
            and report["seven_prerequisites_passed"] is True
            and report["thirteen_owned_fresh_roots_passed"] is True
            and report["all_compiler_import_artifacts_reconciled"] is True,
            "Actual v5 report is not complete for this producer")
    require(report["external_authority_sha256"] == before["authority"]
            and report["outer_zip_sha256"] == before["outer_zip"]
            and report["archive_sha256"] == before["archive"]
            and report["manifest_sha256"] == before["manifest"]
            and report["archive_bytes"] == paths["archive"].stat().st_size
            and 0 < report["archive_bytes"] <= 2 * 1024**3,
            "Acquisition bytes differ from the actual v5 report")
    require(invocation["schema"] == "jain-ea06-actual-verifier-invocation/v1"
            and invocation["exit_code"] == 0 and invocation["verifier_sha256"] == VERIFIER_SHA
            and invocation["report_sha256"] == before["report"]
            and invocation["authority_sha256"] == before["authority"]
            and invocation["archive_sha256"] == before["archive"],
            "Successful actual verifier invocation is not bound")
    artifact = authority["artifact"]
    require(authority["schema"] == "jain-ea06-authenticated-github-acquisition/v1"
            and authority["download"]["method"] == "github_download_workflow_artifact"
            and authority["download"]["artifact_id"] == artifact["id"]
            and authority["run"]["id"] == RUN
            and authority["run"]["run_attempt"] == ATTEMPT
            and authority["run"]["status"] == "completed"
            and authority["run"]["conclusion"] == "success"
            and authority["run"]["head_sha"] == CONTROLLER
            and artifact["id"] == report["github_artifact_id"]
            and artifact["name"] == f"continuation-injectivity-ea06-staged-raw-{RUN}-{ATTEMPT}"
            and artifact["digest"] == "sha256:" + before["outer_zip"]
            and artifact["size_in_bytes"] == paths["outer_zip"].stat().st_size,
            "Independent final artifact authority differs")
    require(json.loads(paths["run_api"].read_bytes()) == authority["run"],
            "Raw run API snapshot differs from effective authority")
    listing = json.loads(paths["artifacts_api"].read_bytes())["artifacts"]
    require([row for row in listing if row["id"] == artifact["id"]] == [artifact],
            "Raw artifact API snapshot differs from effective authority")
    require(paths["checksum"].read_text().split() == [before["archive"], "evidence.tar.gz"],
            "Raw archive sidecar differs")
    output = directory / "publication"
    require(not output.exists(), "Use a new immutable publication directory")
    # This deliberately avoids expanding any raw Audit/log text or streamed rows.
    estimated = (paths["archive"].stat().st_size * 14 + 9) // 10
    estimated += sum(p.stat().st_size * 2 for n, p in paths.items()
                     if n not in ("outer_zip", "archive")) + 16 * 1024**2
    require(estimated + 256 * 1024**2 <= shutil.disk_usage(directory).free,
            "Insufficient bounded space for publication payloads; no inputs were removed")
    objects = output / "objects"
    objects.mkdir(parents=True)
    files = {}

    def put(relative, raw):
        require(relative and not relative.startswith("/") and ".." not in Path(relative).parts
                and DESTINATION + relative not in files, "Unsafe or duplicate fixed publication path")
        require(len(raw) <= 300 * 1024, "Payload exceeds transfer bound")
        blob = git_blob(raw)
        target = objects / blob
        if target.exists():
            require(target.read_bytes() == raw, "Unexpected object hash collision")
        else:
            target.write_bytes(raw)
        row = {"bytes": len(raw), "sha256": digest(raw), "expected_git_blob": blob}
        files[DESTINATION + relative] = row
        return {"path": DESTINATION + relative, **row}

    def binary_parts(relative, stream, expected_bytes, expected_sha):
        rows, offset, h = [], 0, hashlib.sha256()
        while raw := stream.read(PART_BYTES):
            text = base64.encodebytes(raw)
            require(base64.b64decode(b"".join(text.splitlines()), validate=True) == raw,
                    "Binary transport encoding is not lossless")
            row = put(f"{relative}/part-{len(rows):05d}.bin.b64", text)
            rows.append({**row, "encoding": "base64-lines",
                "decoded_offset": offset, "decoded_bytes": len(raw), "decoded_sha256": digest(raw)})
            offset += len(raw)
            h.update(raw)
        require(offset == expected_bytes and h.hexdigest() == expected_sha,
                "Complete binary partition differs from original bytes")
        return {"bytes": offset, "sha256": h.hexdigest(), "parts": rows,
                "representation": "ordered base64-decoded concatenation"}

    with paths["archive"].open("rb") as stream:
        archive = binary_parts("raw-archive", stream, report["archive_bytes"], before["archive"])
    supporting = {}
    for name in ("manifest", "checksum", "authority", "report", "verifier",
                 "run_api", "artifacts_api", "invocation"):
        raw = paths[name].read_bytes()
        raw.decode("utf-8")
        if len(raw) <= PART_BYTES:
            supporting[name] = {"representation": "exact-utf8",
                                "raw_bytes": len(raw), "raw_sha256": before[name],
                                "file": put("support/" + name + ".txt", raw)}
        else:
            compressed = gzip.compress(raw, compresslevel=6, mtime=0)
            from io import BytesIO
            supporting[name] = {
                "representation": "gzip of exact original UTF-8 bytes, then ordered base64 parts",
                "raw_bytes": len(raw), "raw_sha256": before[name],
                "gzip": binary_parts("support/" + name, BytesIO(compressed),
                                     len(compressed), digest(compressed))}
    require({name: file_digest(path) for name, path in paths.items()} == before
            and file_digest(preparer) == preparer_sha,
            "Actual acquisition inputs or preparer changed during publication preparation")
    index = {
        "schema": "jain-ea06-compressed-publication-inventory/v1",
        "publication_state": "prepared locally; no GitHub objects or references created",
        "acceptance": "none; independent semantic and integration reviews remain required",
        "repository": "gexahedron/unit-vector-flows-lean", "destination": DESTINATION,
        "run_id": RUN, "attempt": ATTEMPT, "controller_commit": CONTROLLER,
        "proof_commit": PROOF, "artifact_id": artifact["id"],
        "outer_zip": {"bytes": artifact["size_in_bytes"], "sha256": before["outer_zip"],
                      "authority_sha256": before["authority"]},
        "archive": archive, "supporting": supporting, "files": files,
        "object_files": "objects/<expected_git_blob>", "part_decoded_maximum": PART_BYTES,
        "full_audit_and_compiler_logs": "retained completely in the original raw archive",
        "immutable_verifier_sha256": VERIFIER_SHA, "preparer_sha256": preparer_sha,
        "input_sha256": before, "inputs_stable": True, "index_self_included": False}
    raw_index = encoded(index)
    (output / "publication-inventory.json").write_bytes(raw_index)
    summary = {
        "schema": "jain-ea06-compressed-publication-summary/v1",
        "remote_writes": 0, "payload_count": len(files),
        "archive_parts": len(archive["parts"]), "archive_sha256": before["archive"],
        "inventory_bytes": len(raw_index), "inventory_sha256": digest(raw_index),
        "inventory_expected_git_blob": git_blob(raw_index), "acceptance": "none"}
    (output / "publication-summary.json").write_bytes(encoded(summary))
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
