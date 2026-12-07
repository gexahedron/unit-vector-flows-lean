#!/usr/bin/env python3
"""Preserve one already accepted ordinary-coherent review as compact Git evidence.

This stdlib-only packer performs byte/provenance binding and lossless packaging.
It does not run Lean, rerun or reinterpret the audits, grant acceptance, access
the network, or alter the supplied review materials. The caller must obtain
--review-dir from the authenticated independent-review artifact.
"""
import argparse
import base64
import hashlib
import json
import lzma
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import tempfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
PROOF = "4de192e90a854c32f652008b43ccb5db56f8a55f"
HELPER = "f16c68258bd88121377700dcb0f79bd3bf326d54"
RUN = 47713617924
ATTEMPT = 1
VERIFIER_SHA = "2af0c7273f5887a9e55d5a5bb26ac772a0ac3e4ba08740b27bd52cee83c726fb"
FREEZE_SHA = "6f118e227feb3311c9747c02217855ea7018fd504fe29c08c0bf1eb91b302024"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
MAX_ZIP = 256 * 1024 * 1024
MAX_FILE = 512 * 1024 * 1024
MAX_TOTAL = 4_000_000_000
MAX_FILES = 50000
CHUNK = 3 * 256 * 1024


def need(ok, message):
    if not ok:
        raise ValueError(message)


def safe_path(name):
    need(isinstance(name, str) and 0 < len(name) <= 4096, "Invalid path length/type")
    p = PurePosixPath(name)
    need(name != "." and not p.is_absolute() and str(p) == name
         and ".." not in p.parts and "." not in p.parts and "\\" not in name
         and all(ord(c) >= 32 for c in name), "Unsafe relative path: " + name)
    return name


def json_value(raw):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            need(key not in value, "Duplicate JSON key")
            value[key] = item
        return value
    def invalid(value):
        raise ValueError("Non-finite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def json_file(path):
    need(path.stat().st_size <= 64 * 1024 * 1024, "Oversized JSON input")
    return json_value(path.read_bytes())


def digest_stream(stream):
    h, size = hashlib.sha256(), 0
    while True:
        data = stream.read(CHUNK)
        if not data:
            return {"bytes": size, "sha256": h.hexdigest()}
        size += len(data)
        need(size <= MAX_FILE, "File exceeds preservation bound")
        h.update(data)


def file_record(path):
    with path.open("rb") as stream:
        return digest_stream(stream)


def record_ok(row):
    return (isinstance(row, dict) and set(row) == {"bytes", "sha256"}
            and type(row["bytes"]) is int and 0 <= row["bytes"] <= MAX_FILE
            and isinstance(row["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is not None)


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode("utf-8")


def list_regular(root):
    found = set()
    for current, dirs, files in os.walk(root, followlinks=False):
        for name in dirs + files:
            path = Path(current) / name
            mode = path.lstat().st_mode
            need(not stat.S_ISLNK(mode) and (stat.S_ISDIR(mode) or stat.S_ISREG(mode)),
                 "Review directory contains a link or special entry")
        for name in files:
            found.add(safe_path((Path(current) / name).relative_to(root).as_posix()))
    need(len(found) <= MAX_FILES, "Too many review files")
    return found


def validate_review(root):
    material_path = root / "review-materials-manifest.json"
    need(material_path.is_file() and not material_path.is_symlink(),
         "Completed review-materials manifest is required")
    material_record = file_record(material_path)
    materials = json_file(material_path)
    need(materials["schema"] == "ordinary-coherent-independent-review-materials/v1"
         and materials["proof_commit"] == PROOF and materials["proof_run"] == RUN,
         "Review-materials identity differs")
    inventory = materials["files"]
    need(isinstance(inventory, dict) and "review-materials-manifest.json" not in inventory,
         "Invalid review-materials inventory")
    names = list_regular(root)
    need(names == set(inventory) | {"review-materials-manifest.json"},
         "Review materials have missing or unlisted files")
    total = 0
    for name, expected in inventory.items():
        safe_path(name)
        need(record_ok(expected), "Malformed review-materials record")
        need(file_record(root / name) == expected, "Review-materials bytes differ: " + name)
        total += expected["bytes"]
    need(total <= MAX_TOTAL, "Review materials exceed preservation bound")
    required = {"review.json", "provider.json", "freeze.json", "verify-evidence.py", "evidence.zip"}
    need(required <= names, "Missing accepted review inputs")
    need(inventory["verify-evidence.py"]["sha256"] == VERIFIER_SHA
         and inventory["freeze.json"]["sha256"] == FREEZE_SHA,
         "Reviewed checker or trusted freeze bytes differ")
    review, provider, freeze = (json_file(root / name)
                               for name in ("review.json", "provider.json", "freeze.json"))
    need(review["schema"] == "ordinary-coherent-independent-review/v1"
         and review["status"] == "accepted"
         and review["proof_commit"] == PROOF and review["helper_commit"] == HELPER
         and review["run_id"] == RUN and review["run_attempt"] == ATTEMPT
         and review["verifier_sha256"] == VERIFIER_SHA
         and review["trusted_freeze_sha256"] == FREEZE_SHA
         and review["provider_input_sha256"] == inventory["provider.json"]["sha256"],
         "An exact, already accepted review is required")
    need(freeze["schema"] == "ordinary-coherent-independent-freeze/v1"
         and freeze["repository"] == REPOSITORY and freeze["proof_commit"] == PROOF
         and freeze["helper_commit"] == HELPER and freeze["run_id"] == RUN
         and freeze["run_attempt"] == ATTEMPT, "Trusted freeze identity differs")
    need(provider["schema"] == "ordinary-coherent-independent-provider/v1", "Wrong provider schema")
    run, artifact = provider["run"], provider["artifact"]
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT
         and run["status"] == "completed" and run["conclusion"] == "success"
         and run["head_sha"] == HELPER and run["event"] == "pull_request"
         and run["path"] == freeze["workflow_path"]
         and run["repository"]["full_name"] == REPOSITORY
         and run["repository"]["id"] == freeze["repository_id"],
         "Accepted review provider run differs")
    need(artifact["id"] == review["artifact_id"] and artifact["expired"] is False
         and artifact["name"] == "ordinary-coherent-evidence-47713617924-1"
         and artifact["workflow_run"]["id"] == RUN
         and artifact["workflow_run"]["head_sha"] == HELPER
         and artifact["workflow_run"]["repository_id"] == freeze["repository_id"]
         and artifact["workflow_run"]["head_repository_id"] == freeze["repository_id"],
         "Accepted review artifact identity differs")
    zip_record = inventory["evidence.zip"]
    need(0 < zip_record["bytes"] <= MAX_ZIP
         and zip_record["bytes"] == artifact["size_in_bytes"]
         and artifact["digest"] == "sha256:" + zip_record["sha256"]
         and review["artifact_sha256"] == zip_record["sha256"],
         "Original ZIP differs from accepted provider identity")
    commit = provider["workflow_commit"]
    need(commit["sha"] == review["workflow_commit"]
         and (commit["sha"] == HELPER or HELPER in {p["sha"] for p in commit["parents"]})
         and provider["workflow_tree"]["sha"] == commit["tree"]["sha"]
         and provider["workflow_tree"]["truncated"] is False,
         "Accepted workflow commit/tree identity differs")
    targets = freeze["source_spec"]["targets"]
    need(len(targets) == len(set(targets)) == 13
         and all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", m)
                 for m in targets)
         and review["fresh_strict_targets"] == 13
         and review["actual_owned_artifact_files_verified"] == 78,
         "Accepted target inventory differs")
    all_inputs = {**inventory, "review-materials-manifest.json": material_record}
    return materials, all_inputs, names, review, provider, freeze


def validate_zip(archive, review, freeze):
    members, seen, total = {}, set(), 0
    entries = archive.infolist()
    need(0 < len(entries) <= MAX_FILES, "Unexpected ZIP entry count")
    for row in entries:
        name = safe_path(row.filename[:-1] if row.is_dir() else row.filename)
        need(name not in seen and not row.flag_bits & 1, "Duplicate/encrypted ZIP entry")
        seen.add(name)
        mode = stat.S_IFMT(row.external_attr >> 16)
        if row.is_dir():
            need(mode in (0, stat.S_IFDIR), "Non-directory ZIP entry")
            continue
        need(mode in (0, stat.S_IFREG) and 0 <= row.file_size <= MAX_FILE,
             "Special or oversized ZIP file")
        total += row.file_size
        need(total <= MAX_TOTAL, "Uncompressed ZIP exceeds preservation bound")
        members[name] = row
    need("manifest.json" in members and members["manifest.json"].file_size <= 64 * 1024 * 1024,
         "Original bounded manifest is missing")
    raw = archive.read(members["manifest.json"])
    manifest_record = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    need(manifest_record["sha256"] == review["manifest_sha256"],
         "Original manifest differs from the accepted review")
    manifest = json_value(raw)
    need(manifest["schema"] == "ordinary-coherent-evidence/v1"
         and manifest["candidate_complete"] is True and manifest["source_commit"] == PROOF
         and manifest["run_id"] == str(RUN) and manifest["run_attempt"] == str(ATTEMPT)
         and manifest["compiler_sha256"] == freeze["compiler_sha256"],
         "Original manifest identity differs")
    records = manifest["files"]
    need(isinstance(records, dict) and "manifest.json" not in records
         and set(members) == set(records) | {"manifest.json"},
         "Original manifest does not inventory every ZIP file")
    for name, expected in records.items():
        safe_path(name)
        need(record_ok(expected) and members[name].file_size == expected["bytes"],
             "Original manifest record differs")
        with archive.open(members[name]) as stream:
            need(digest_stream(stream) == expected, "Original evidence bytes differ: " + name)
    need(review["manifest_files_verified"] == len(records), "Accepted manifest file count differs")
    return members, {**records, "manifest.json": manifest_record}, manifest_record


def write_bytes(root, name, data):
    path = root / safe_path(name)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)


def bundle_evidence(archive, members, records, excluded, destination):
    stream_hash, stream_bytes, retained_bytes = hashlib.sha256(), 0, 0
    retained = sorted(set(members) - excluded)
    with lzma.open(destination, "wb", format=lzma.FORMAT_XZ,
                   check=lzma.CHECK_SHA256, preset=6) as output:
        def emit(data):
            nonlocal stream_bytes
            stream_hash.update(data)
            stream_bytes += len(data)
            output.write(data)
        for name in retained:
            emit(b'{"path":' + json.dumps(name, ensure_ascii=True).encode("ascii") + b',"base64":"')
            h, size, carry = hashlib.sha256(), 0, b""
            with archive.open(members[name]) as source:
                while True:
                    data = source.read(CHUNK)
                    if not data:
                        break
                    size += len(data)
                    need(size <= records[name]["bytes"], "ZIP member changed while preserving")
                    h.update(data)
                    joined = carry + data
                    cut = len(joined) - len(joined) % 3
                    emit(base64.b64encode(joined[:cut]))
                    carry = joined[cut:]
            if carry:
                emit(base64.b64encode(carry))
            emit(b'"}\n')
            need({"bytes": size, "sha256": h.hexdigest()} == records[name],
                 "Preserved member differs: " + name)
            retained_bytes += size
    return {"path": destination.name, "compression": "XZ; preset=6; SHA256 integrity check",
            "record_format": "UTF-8 JSONL, one {path,base64} record per original regular file",
            "record_order": "ascending original path; no generated timestamps",
            "records": len(retained), "retained_original_bytes": retained_bytes,
            "jsonl_bytes": stream_bytes, "jsonl_sha256": stream_hash.hexdigest()}


def pack(root, destination):
    materials, inventory, material_names, review, provider, freeze = validate_review(root)
    need(not os.path.lexists(destination), "Refusing an existing output")
    need(not destination.is_relative_to(root), "Output must be outside the input review directory")
    need(destination.parent.is_dir(), "Output parent must already exist")
    stage = Path(tempfile.mkdtemp(prefix="." + destination.name + "-", dir=destination.parent))
    try:
        targets = freeze["source_spec"]["targets"]
        excluded = {"target-artifacts/" + m.replace(".", "/") + part for m in targets for part in PARTS}
        readable = {"manifest.json", "ordinary-coherent-acceptance-candidate.json", "audit-summary.json"}
        readable |= {"receipts/" + m + ".json" for m in targets}
        readable |= {"logs/" + m + ".log" for m in targets}
        with zipfile.ZipFile(root / "evidence.zip") as archive:
            members, records, manifest_record = validate_zip(archive, review, freeze)
            need(len(excluded) == 78
                 and {p for p in members if p.startswith("target-artifacts/")} == excluded,
                 "Only the exact 78 owned compiled outputs may be omitted")
            need(readable <= set(members), "Readable target evidence is incomplete")
            bundle = bundle_evidence(archive, members, records, excluded,
                                     stage / "evidence-records.jsonl.xz")
            for name in sorted(readable):
                write_bytes(stage, "readable/evidence/" + name, archive.read(members[name]))
            excluded_records = {name: records[name] for name in sorted(excluded)}
            original_count, original_bytes = len(members), sum(row["bytes"] for row in records.values())
        review_names = sorted(material_names - {"evidence.zip"})
        for name in review_names:
            write_bytes(stage, "readable/review/" + name, (root / name).read_bytes())
        write_bytes(stage, "pack-durable-evidence.py", Path(__file__).read_bytes())
        instructions = [
            "Authenticate index.json through its integration Git commit; verify every file against files.",
            "The JSONL bundle decompresses with Python lzma or xz. Each line has only path and base64; "
            "decode with base64 validation into a new directory, enforcing canonical relative paths, "
            "no links or duplicate paths, 50000 records, 512 MiB per file and 4 GB total.",
            "Check restored files against readable/evidence/manifest.json; restore manifest.json itself "
            "from its bundle record and check original_artifact.manifest_sha256. The only missing "
            "original regular files must be the exact excluded_target_artifacts inventory.",
            "The bundle retains every other original evidence byte, including complete project receipts, "
            "source/import closure snapshots, source copies, helpers and configurations. The readable "
            "copies are byte-identical conveniences, not replacement evidence.",
            "To rerun the original independent check, obtain the original ZIP identified by "
            "original_artifact and match its size/SHA256. Run python "
            "readable/review/verify-evidence.py --freeze readable/review/freeze.json "
            "--provider readable/review/provider.json --evidence /path/to/evidence.zip "
            "--report /path/outside-the-evidence/new-review.json.",
            "To reproduce this durable package, obtain the authenticated original independent-review "
            "materials, then run python pack-durable-evidence.py --review-dir /path/to/review-materials "
            "--out /path/to/new-directory. XZ uses fixed parameters and no timestamps; byte reproduction "
            "assumes the same Python/liblzma encoder.",
            "The original ZIP container and 78 compiled outputs are not retained. This package cannot "
            "reconstruct them or rerun the verifier without the original ZIP. Their exact hashes/sizes "
            "remain recorded. No new mathematical acceptance or blueprint status is granted."
        ]
        readme = ("# Durable ordinary-coherent evidence\n\n"
                  "This package preserves the already accepted independent review for proof " + PROOF
                  + ", helper " + HELPER + ", run " + str(RUN) + ", attempt 1.\n\n"
                  + "\n\n".join(str(i + 1) + ". " + text for i, text in enumerate(instructions)) + "\n")
        write_bytes(stage, "README.md", readme.encode("utf-8"))
        output_files = {name: file_record(stage / name) for name in sorted(list_regular(stage))}
        index = {
            "schema": "ordinary-coherent-durable-evidence/v1",
            "status": "preserved-accepted-review",
            "repository": REPOSITORY, "proof_commit": PROOF, "helper_commit": HELPER,
            "run_id": RUN, "run_attempt": ATTEMPT, "review_head": materials["review_head"],
            "accepted_review": {"path": "readable/review/review.json",
                                "sha256": inventory["review.json"]["sha256"],
                                "verifier_sha256": VERIFIER_SHA, "freeze_sha256": FREEZE_SHA,
                                "provider_sha256": inventory["provider.json"]["sha256"],
                                "workflow_commit": review["workflow_commit"]},
            "original_artifact": {"id": provider["artifact"]["id"], "name": provider["artifact"]["name"],
                                  **inventory["evidence.zip"],
                                  "provider_path": "readable/review/provider.json",
                                  "manifest_path": "readable/evidence/manifest.json",
                                  "manifest_sha256": manifest_record["sha256"],
                                  "manifest_bytes": manifest_record["bytes"],
                                  "regular_files": original_count, "regular_bytes": original_bytes},
            "source_files": freeze["source_spec"]["files"],
            "bundle": bundle, "excluded_target_artifacts": excluded_records,
            "readable_evidence": {name: "readable/evidence/" + name for name in sorted(readable)},
            "review_materials": {name: "readable/review/" + name for name in review_names},
            "files": output_files,
            "file_inventory_scope": "Every durable file except index.json; the index is bound by its Git blob.",
            "boundary": "Lossless preservation of all original regular evidence files except the exact 78 "
                        "target compiled outputs. All authenticated review materials except the original ZIP "
                        "are readable. Existing accepted review is reused; no compiler/audit interpretation "
                        "or new acceptance occurs. Frozen Lean sources remain authoritative at proof_commit.",
            "reproduction": instructions}
        write_bytes(stage, "index.json", json_bytes(index))
        # Copying and compression must not race an input change.
        need(list_regular(root) == material_names, "Review file set changed during preservation")
        for name, expected in inventory.items():
            need(file_record(root / name) == expected, "Review bytes changed during preservation")
        need(not os.path.lexists(destination), "Output appeared during preservation")
        os.rename(stage, destination)
        return {"status": index["status"], "index": file_record(destination / "index.json"),
                "durable_files": len(output_files) + 1, "bundle_records": bundle["records"],
                "excluded_target_artifacts": len(excluded_records)}
    finally:
        if stage.exists():
            shutil.rmtree(stage)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--review-dir", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    root = args.review_dir.resolve(strict=True)
    need(root.is_dir(), "Review input must be a directory")
    destination = args.out.absolute()
    need(not os.path.lexists(destination), "Refusing an existing output")
    destination = destination.parent.resolve(strict=True) / destination.name
    print(json.dumps(pack(root, destination), sort_keys=True))


if __name__ == "__main__":
    main()
