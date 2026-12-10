#!/usr/bin/env python3
"""Export one authenticated raw packet as detached Git blobs only.

DRAFT: artifact identity is deliberately incomplete and fails closed.
No Lean, verifier, tree, commit, ref, branch, or status mutation is performed.
Root must independently review the index before attaching its fixed paths.
"""
from __future__ import annotations

import argparse
import base64
import codecs
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tarfile
import tempfile
import time
import traceback
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
SOURCE_BRANCH = "codex/continuation-injectivity-ea06"
SOURCE_RUN = 48447907524
SOURCE_ATTEMPT = 1
SOURCE_CONTROLLER = "e2cac9ff7b950d90cb66649a3cffb891e61145d0"
PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
ARTIFACT_ID = 0
ARTIFACT_BYTES = 0
ARTIFACT_SHA256 = ""
ARTIFACT_NAME = "continuation-injectivity-ea06-raw-48447907524-1"
HELPER = "tools/lean/continuation_injectivity_ea06_export.py"
WORKFLOW = ".github/workflows/continuation-injectivity-ea06-export.yml"
DESTINATION = "docs/validation/continuation-injectivity-ea06/hosted-48447907524/"
ACTION = "continuation-maps--breaking-injectivity"
PREFIX = "JainFirst.Unconditional.ContinuationInjectivity."
OWNED = sorted(PREFIX + x for x in (
    "Alignment", "RetainedAlignment", "PhysicalMaps", "Injectivity",
    "ManifoldShiftIntegral", "PhaseKernel", "ReferenceDerivative", "KernelPhase",
    "SameReference", "RetainedInjectivity", "RetainedFamilies", "Paper", "Audit"))
EXTRA = sorted((
    "JainFirst.Analysis.SmoothBoundedObservationIntegral",
    "JainFirst.Floer.StripFiniteWindowSeparation",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesAmbient",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesGraph",
    "JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical",
    "JainFirst.Unconditional.ContinuationJets.Displacement",
    "JainFirst.Unconditional.Gluing.StripTranslationContinuity"))
API = "repos/" + REPOSITORY
RUN_ROUTE = API + f"/actions/runs/{SOURCE_RUN}/attempts/{SOURCE_ATTEMPT}"
ZIP_LIMIT = 1024**3
RAW_LIMIT = 385 * 1024**2
BINARY_PART_BYTES = 384 * 1024
TEXT_PART_BYTES = 512 * 1024
HEX64 = re.compile(r"[0-9a-f]{64}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=unique_object)


def safe_name(name):
    p = PurePosixPath(name)
    require(bool(name) and not p.is_absolute() and ".." not in p.parts
            and p.as_posix() == name and not any(ord(c) < 32 for c in name),
            "Unsafe or noncanonical member/path")
    return name


def gh_get(route):
    allowed = {RUN_ROUTE, API + f"/actions/artifacts/{ARTIFACT_ID}"}
    require(route in allowed, "Read route is outside the pinned source authority")
    return subprocess.check_output(["gh", "api", "--method", "GET", route])


def put_git_blob(data):
    # Deliberately no generic mutation method or caller-supplied write route.
    payload = json.dumps({"content": base64.b64encode(data).decode("ascii"),
                          "encoding": "base64"}).encode("ascii")
    result = parse(subprocess.check_output(
        ["gh", "api", "--method", "POST", API + "/git/blobs", "--input", "-"],
        input=payload))
    expected = hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()
    require(result.get("sha") == expected, "Created Git blob does not bind exact bytes")
    time.sleep(1)
    return {"git_blob": expected, "sha256": sha(data), "bytes": len(data)}


def exporter_identity():
    require(ARTIFACT_ID > 0 and 0 < ARTIFACT_BYTES <= ZIP_LIMIT
            and bool(HEX64.fullmatch(ARTIFACT_SHA256)),
            "Artifact ID, byte count, and SHA-256 must be explicitly pinned after completion")
    repo = Path(__file__).resolve().parents[2]
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    expected = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted",
                "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_EVENT_NAME": "push",
                "GITHUB_REF": "refs/heads/" + SOURCE_BRANCH,
                "GITHUB_SHA": head, "GITHUB_WORKFLOW_SHA": head}
    require(all(os.environ.get(k) == v for k, v in expected.items()),
            "Unexpected exporter workflow producer")
    controls = {}
    for name in (HELPER, WORKFLOW):
        actual = (repo / name).read_bytes()
        committed = subprocess.check_output(["git", "show", head + ":" + name], cwd=repo)
        require(actual == committed, "Exporter differs from its immutable source")
        controls[name] = {"sha256": sha(actual), "bytes": len(actual)}
    return {"controller_commit": head, "controls": controls,
            "run_id": os.environ["GITHUB_RUN_ID"],
            "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "acceptance": "raw-export-only"}


def source_authority(run, artifact):
    expected = {"id": SOURCE_RUN, "run_attempt": SOURCE_ATTEMPT,
                "head_sha": SOURCE_CONTROLLER, "head_branch": SOURCE_BRANCH,
                "event": "push", "status": "completed",
                "path": ".github/workflows/continuation-injectivity-ea06.yml"}
    require(all(run.get(k) == v for k, v in expected.items())
            and isinstance(run.get("conclusion"), str) and bool(run["conclusion"])
            and all(run.get(k, {}).get("full_name") == REPOSITORY
                    for k in ("repository", "head_repository")),
            "Pinned completed source run differs")
    expected = {"id": ARTIFACT_ID, "name": ARTIFACT_NAME, "expired": False,
                "size_in_bytes": ARTIFACT_BYTES, "digest": "sha256:" + ARTIFACT_SHA256}
    binding = artifact.get("workflow_run", {})
    require(all(artifact.get(k) == v for k, v in expected.items())
            and binding.get("id") == SOURCE_RUN
            and binding.get("head_sha") == SOURCE_CONTROLLER
            and binding.get("repository_id") == REPOSITORY_ID
            and binding.get("head_repository_id") == REPOSITORY_ID,
            "Pinned source artifact differs")


def download_zip(destination):
    command = ["gh", "api", "--method", "GET",
               API + f"/actions/artifacts/{ARTIFACT_ID}/zip"]
    process = subprocess.Popen(command, stdout=subprocess.PIPE)
    require(process.stdout is not None, "Artifact transport stream is absent")
    count = 0
    try:
        with destination.open("xb") as output:
            while block := process.stdout.read(1024 * 1024):
                count += len(block)
                require(count <= ARTIFACT_BYTES, "Artifact exceeds its authenticated byte count")
                output.write(block)
        require(process.wait() == 0, "Authenticated artifact download failed")
    finally:
        process.stdout.close()
        if process.poll() is None:
            process.kill()
            process.wait()
    require(count == ARTIFACT_BYTES and file_sha(destination) == ARTIFACT_SHA256,
            "Authenticated outer ZIP bytes differ")


def extract_packet(outer, archive):
    inventory = {}
    with zipfile.ZipFile(outer) as zipped:
        entries = zipped.infolist()
        require(len(entries) <= 20000, "Outer ZIP entry count exceeds reviewed bound")
        total = 0
        for entry in entries:
            require(not entry.is_dir() and not entry.flag_bits & 1
                    and entry.filename == entry.orig_filename
                    and stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG),
                    "Unexpected nonregular/encrypted ZIP member")
            name = safe_name(entry.filename)
            require(name not in inventory, "Duplicate outer ZIP member")
            total += entry.file_size
            require(total <= ZIP_LIMIT and entry.file_size <= RAW_LIMIT,
                    "Outer ZIP inventory exceeds reviewed bounds")
            with zipped.open(entry) as stream:
                h = hashlib.sha256()
                count = 0
                while block := stream.read(1024 * 1024):
                    h.update(block)
                    count += len(block)
            require(count == entry.file_size, "Truncated outer ZIP member")
            inventory[name] = {"bytes": count, "sha256": h.hexdigest()}
        required = {"packet/evidence.tar.gz", "packet/evidence.sha256", "packet/manifest.json"}
        require(required <= set(inventory), "Raw packet or sidecars are missing")
        require(inventory["packet/evidence.sha256"]["bytes"] <= 256
                and inventory["packet/manifest.json"]["bytes"] <= 16 * 1024**2,
                "Oversized raw packet sidecar")
        checksum = zipped.read("packet/evidence.sha256").decode("ascii").split()
        require(checksum == [inventory["packet/evidence.tar.gz"]["sha256"], "evidence.tar.gz"],
                "Raw archive checksum sidecar differs")
        with zipped.open("packet/evidence.tar.gz") as source, archive.open("xb") as output:
            while block := source.read(1024 * 1024):
                output.write(block)
        manifest_bytes = zipped.read("packet/manifest.json")
    require(file_sha(archive) == checksum[0], "Copied raw archive bytes differ")
    return manifest_bytes, inventory


def verify_packet(archive, outside_manifest):
    manifest = parse(outside_manifest)
    require(manifest.get("schema") == "continuation-injectivity-hosted-raw-evidence-ea06/v1"
            and manifest.get("proof_commit") == PROOF
            and manifest.get("controller_commit") == SOURCE_CONTROLLER
            and manifest.get("action") == ACTION and manifest.get("owned_roots") == OWNED
            and manifest.get("audit_roots") == [PREFIX + "Audit"]
            and manifest.get("allowed_prerequisites") == EXTRA
            and manifest.get("borrowed_dependency_bodies_included") is False,
            "Raw manifest producer or scope differs")
    expected = manifest["files"]
    require(isinstance(expected, dict) and len(expected) <= 20000,
            "Invalid raw manifest inventory")
    for name, row in expected.items():
        safe_name(name)
        require(name != "manifest.json" and set(row) == {"bytes", "sha256"}
                and type(row["bytes"]) is int and 0 <= row["bytes"] <= RAW_LIMIT
                and bool(HEX64.fullmatch(row["sha256"])), "Invalid raw manifest member")
    seen, total = {}, 0
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            name = safe_name(member.name)
            require(member.isfile() and not member.issparse() and name not in seen,
                    "Nonregular, sparse, or duplicate raw member")
            total += member.size
            require(0 <= member.size <= RAW_LIMIT and total <= RAW_LIMIT,
                    "Raw packet exceeds its bounded inventory")
            stream = tar.extractfile(member)
            require(stream is not None, "Raw member stream is absent")
            if not seen:
                require(name == "manifest.json" and member.size == len(outside_manifest)
                        and stream.read() == outside_manifest,
                        "Internal and external raw manifests differ")
                seen[name] = {"bytes": member.size, "sha256": sha(outside_manifest)}
                continue
            require(name in expected and member.size == expected[name]["bytes"],
                    "Unexpected raw member or byte length")
            decoder = codecs.getincrementaldecoder("utf-8")() if name.endswith((".json", ".log")) else None
            h, count = hashlib.sha256(), 0
            while block := stream.read(1024 * 1024):
                h.update(block)
                count += len(block)
                if decoder is not None:
                    decoder.decode(block)
            if decoder is not None:
                decoder.decode(b"", final=True)
            row = {"bytes": count, "sha256": h.hexdigest()}
            require(row == expected[name], "Raw member byte digest differs")
            seen[name] = row
    require(set(seen) == set(expected) | {"manifest.json"}, "Raw packet inventory is incomplete")
    return seen, total


def export_blobs(archive, outside_manifest, members, transport, authority, identity, output):
    blobs = {}
    def put(relative, data):
        safe_name(relative)
        path = DESTINATION + relative
        require(path not in blobs, "Duplicate intended publication path")
        row = put_git_blob(data)
        blobs[path] = row
        print("EA06_RAW_EXPORT_BLOB " + json.dumps({"path": path, **row}, sort_keys=True), flush=True)
        return {"path": path, **row}

    for name, raw in authority.items():
        put("authority/" + name, raw)
    put("authority/exporter.json", json_bytes(identity))
    put("authority/outer-members.json", json_bytes(transport))
    put("authority/packet-manifest.json", outside_manifest)

    archive_parts = []
    archive_hash, offset = hashlib.sha256(), 0
    with archive.open("rb") as stream:
        while block := stream.read(BINARY_PART_BYTES):
            encoded = base64.encodebytes(block)
            require(base64.b64decode(b"".join(encoded.splitlines()), validate=True) == block,
                    "Archive base64 representation is not lossless")
            item = put(f"raw-archive/part-{len(archive_parts):05d}.bin.b64", encoded)
            archive_parts.append({**item, "encoding": "base64-lines",
                "decoded_offset": offset, "decoded_bytes": len(block), "decoded_sha256": sha(block)})
            archive_hash.update(block)
            offset += len(block)
    original_archive = transport["packet/evidence.tar.gz"]
    require(offset == archive.stat().st_size == original_archive["bytes"]
            and archive_hash.hexdigest() == file_sha(archive) == original_archive["sha256"],
            "Complete archive partition does not reassemble the authenticated original member")

    member_index = {}
    with tarfile.open(archive, "r|gz") as tar:
        for ordinal, member in enumerate(tar):
            name = safe_name(member.name)
            record = dict(members[name])
            record["text_parts"] = None
            if name.endswith((".json", ".log")):
                source = tar.extractfile(member)
                require(source is not None, "Text member stream is absent")
                decoder = codecs.getincrementaldecoder("utf-8")()
                text_parts, position, text_hash = [], 0, hashlib.sha256()
                while block := source.read(TEXT_PART_BYTES - 4):
                    raw = decoder.decode(block).encode("utf-8")
                    require(len(raw) <= TEXT_PART_BYTES, "UTF-8 part exceeds reviewed bound")
                    if raw:
                        item = put(f"text/member-{ordinal:05d}-part-{len(text_parts):05d}.txt", raw)
                        text_parts.append({**item, "offset": position, "encoding": "utf-8"})
                        position += len(raw)
                        text_hash.update(raw)
                tail = decoder.decode(b"", final=True).encode("utf-8")
                if tail or not text_parts:
                    item = put(f"text/member-{ordinal:05d}-part-{len(text_parts):05d}.txt", tail)
                    text_parts.append({**item, "offset": position, "encoding": "utf-8"})
                    position += len(tail)
                    text_hash.update(tail)
                require(position == record["bytes"] and text_hash.hexdigest() == record["sha256"],
                        "UTF-8 partition does not reassemble the exact raw member")
                record["text_parts"] = text_parts
            member_index[name] = record
    require(set(member_index) == set(members), "Export member inventory changed")
    index = {"schema": "jain-ea06-detached-raw-export/v1", "acceptance": "none",
        "purpose": "Lossless raw transport only; no compiler, audit, or mathematical acceptance",
        "repository": REPOSITORY, "intended_destination": DESTINATION,
        "proof_commit": PROOF, "source_controller_commit": SOURCE_CONTROLLER,
        "source_run": SOURCE_RUN, "source_attempt": SOURCE_ATTEMPT,
        "artifact_id": ARTIFACT_ID, "outer_zip_bytes": ARTIFACT_BYTES,
        "outer_zip_sha256": ARTIFACT_SHA256, "exporter": identity,
        "archive": {"bytes": offset, "sha256": archive_hash.hexdigest(),
                    "parts": archive_parts, "representation": "ordered base64-decoded concatenation"},
        "packet_manifest_sha256": sha(outside_manifest), "members": member_index,
        "files": blobs, "index_self_included": False,
        "publication": "Root must review this index and attach only its fixed paths; exporter created no refs"}
    raw_index = json_bytes(index)
    final = put_git_blob(raw_index)
    result = {"path": DESTINATION + "index.json", **final, "acceptance": "none",
              "artifact_id": ARTIFACT_ID, "source_run": SOURCE_RUN,
              "exported_blob_count_excluding_index": len(blobs)}
    (output / "export-index.json").write_bytes(raw_index)
    (output / "export-final.json").write_bytes(json_bytes(result))
    print("EA06_RAW_EXPORT_INDEX " + json.dumps(result, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    require(not (output / "export-final.json").exists(), "Refusing to overwrite an earlier export")
    try:
        identity = exporter_identity()
        raw_run = gh_get(RUN_ROUTE)
        raw_artifact = gh_get(API + f"/actions/artifacts/{ARTIFACT_ID}")
        source_authority(parse(raw_run), parse(raw_artifact))
        (output / "source-run.json").write_bytes(raw_run)
        (output / "source-artifact.json").write_bytes(raw_artifact)
        with tempfile.TemporaryDirectory(prefix="ea06-authenticated-raw-export-") as temp:
            outer, archive = Path(temp) / "artifact.zip", Path(temp) / "evidence.tar.gz"
            download_zip(outer)
            outside_manifest, transport = extract_packet(outer, archive)
            members, _ = verify_packet(archive, outside_manifest)
            export_blobs(archive, outside_manifest, members, transport,
                {"source-run.json": raw_run, "source-artifact.json": raw_artifact}, identity, output)
    except Exception:
        (output / "export-failure.log").write_text(traceback.format_exc())
        raise


if __name__ == "__main__":
    main()
