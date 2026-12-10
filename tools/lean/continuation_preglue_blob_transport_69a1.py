#!/usr/bin/env python3
"""Optional immutable Git-blob storage only; never creates trees, commits or refs."""
import base64
import hashlib
import json
from pathlib import Path, PurePosixPath
import resource
import subprocess
import sys
import tempfile

from continuation_preglue_hosted_69a1 import (
    COLLECTOR, CONFIG, FIXED_TOOLS, HASH, NAMES, PREFIX, REPO,
    check_packet, digest, read_config, read_json, require, write_json,
)

EVIDENCE = Path("transport-input/evidence")
REVIEW = Path("transport-input/review")
OUT = Path("blob-export")
MAX_FILE = 64 * 1024**2
MAX_PACKET = 512 * 1024**2
MAX_REVIEW = 64 * 1024**2
MAX_FILES = 512
REVIEW_NAMES = {
    "pin-config.json", "collector-pin.json", "tooling.json", "hosted-review.json",
    "verifier.log", "verifier/review.json", "verifier/audit-public-contract.json",
}


def safe(name):
    p = PurePosixPath(name)
    return (bool(name) and not p.is_absolute() and "\\" not in name
            and ".." not in p.parts and ".git" not in p.parts and p.as_posix() == name)


def regular_files(root):
    require(root.resolve() == Path.cwd().resolve() / root
            and root.is_dir() and not root.is_symlink(), "Unsafe input directory")
    result = {}
    for path in root.rglob("*"):
        require(not path.is_symlink(), "Symlink in transport input")
        if path.is_dir():
            continue
        require(path.is_file(), "Nonregular transport input")
        name = path.relative_to(root).as_posix()
        require(safe(name), "Unsafe transport member name")
        result[name] = path
        require(len(result) <= MAX_FILES, "Transport file-count bound exceeded")
    return result


def freeze_inputs(config):
    actual = regular_files(EVIDENCE)
    review = regular_files(REVIEW)
    manifest = check_packet(config, EVIDENCE)
    require(manifest["borrowed_binaries_included"] is False
            and manifest["checkpoint_code_executed"] is False
            and manifest["owned_roots"] == sorted([PREFIX + n for n in NAMES] + [PREFIX + "Audit"]),
            "Wrong original bounded-packet scope")
    require(digest(EVIDENCE / "collector.py") == FIXED_TOOLS[COLLECTOR],
            "Unreviewed raw collector")
    files = manifest["files"]
    require(isinstance(files, dict) and len(files) < MAX_FILES
            and "manifest.json" not in files, "Invalid raw inventory")
    require(set(actual) == set(files) | {"manifest.json"}, "Incomplete or extra original raw members")
    records = []
    total = 0
    for name in sorted(actual):
        path = actual[name]
        size = path.stat().st_size
        require(size <= MAX_FILE, "Raw member exceeds byte bound")
        expected = {"bytes": size, "sha256": digest(path)} if name == "manifest.json" else files[name]
        require(isinstance(expected, dict) and type(expected["bytes"]) is int
                and expected["bytes"] >= 0 and isinstance(expected["sha256"], str)
                and HASH.fullmatch(expected["sha256"])
                and expected["bytes"] == size and digest(path) == expected["sha256"],
                "Raw member differs from unchanged packet manifest")
        total += size
        require(total <= MAX_PACKET, "Raw packet exceeds aggregate bound")
        records.append(("evidence/" + name, path, size, expected["sha256"]))
    require(set(review) <= REVIEW_NAMES
            and {"pin-config.json", "collector-pin.json", "tooling.json", "hosted-review.json"} <= set(review),
            "Unexpected or incomplete review output")
    require((REVIEW / "pin-config.json").read_bytes() == CONFIG.read_bytes()
            and read_json(REVIEW / "collector-pin.json") == config["collector_pin"],
            "Reviewed configuration differs across jobs")
    require(read_json(REVIEW / "tooling.json") == {
                "config_sha256": digest(CONFIG), "tool_sha256": config["tool_sha256"]},
            "Reviewed executable identities differ across jobs")
    review_total = 0
    for name in sorted(review):
        path = review[name]
        size = path.stat().st_size
        require(size <= MAX_FILE, "Review member exceeds byte bound")
        review_total += size
        require(review_total <= MAX_REVIEW, "Review output exceeds aggregate bound")
        records.append(("review/" + name, path, size, digest(path)))
    require(len(records) <= MAX_FILES, "Combined transport inventory exceeds bound")
    return records, digest(EVIDENCE / "manifest.json"), total, review_total


def create_blob(data):
    expected = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    request = json.dumps({"encoding": "base64",
                          "content": base64.b64encode(data).decode("ascii")}).encode()
    command = ["gh", "api", "--hostname", "github.com", "--method", "POST",
               "repos/" + REPO + "/git/blobs", "--input", "-"]
    def cap():
        resource.setrlimit(resource.RLIMIT_FSIZE, (1024**2, 1024**2))
    with tempfile.TemporaryFile() as response:
        completed = subprocess.run(command, input=request, stdout=response,
                                   stderr=subprocess.DEVNULL, timeout=180,
                                   preexec_fn=cap, check=False)
        require(completed.returncode == 0, "Fixed Git-blob POST failed")
        response.seek(0)
        raw = response.read(1024**2 + 1)
    require(len(raw) <= 1024**2, "Oversized Git-blob response")
    result = json.loads(raw)
    require(result["sha"] == expected
            and result["url"] == "https://api.github.com/repos/" + REPO + "/git/blobs/" + expected,
            "GitHub did not return the locally computed Git blob")
    return expected


def main():
    require(len(sys.argv) == 1 and not OUT.exists(), "Unexpected exporter arguments or existing output")
    OUT.mkdir()
    index = {"schema": "continuation-preglue-immutable-blob-index-69a1/v1",
             "status": "incomplete-transport-no-proof-acceptance",
             "repository": REPO, "files": {}, "ref_mutations": False,
             "tree_or_commit_creation": False, "mathematical_acceptance": "none"}
    code = 1
    try:
        config = read_config()
        require(config["git_blob_transport_enabled"] is True,
                "Optional Git-blob transport is disabled")
        records, manifest_hash, packet_bytes, review_bytes = freeze_inputs(config)
        # Every file is checked before the first write. No arbitrary endpoint is accepted.
        index.update(original_pin=config["collector_pin"], original_job_id=config["job_id"],
                     original_artifact_id=config["artifact_id"],
                     original_artifact_digest=config["artifact_digest"],
                     packet_manifest_sha256=manifest_hash, packet_bytes=packet_bytes,
                     review_bytes=review_bytes, expected_files=len(records),
                     exporter_sha256=digest(Path(__file__)),
                     config_sha256=digest(CONFIG))
        for name, path, size, expected in records:
            data = path.read_bytes()
            require(len(data) == size and len(data) <= MAX_FILE
                    and hashlib.sha256(data).hexdigest() == expected,
                    "Input changed after complete transport preflight")
            blob = create_blob(data)
            index["files"][name] = {"bytes": size, "sha256": expected, "git_blob_sha1": blob}
            write_json(OUT / "index.json", index)
        require(len(index["files"]) == len(records), "Incomplete immutable transport")
        index["status"] = "complete-immutable-transport-no-proof-acceptance"
        write_json(OUT / "index.json", index)
        raw = (OUT / "index.json").read_bytes()
        require(len(raw) <= 8 * 1024**2, "Transport index exceeds bound")
        index_blob = create_blob(raw)
        summary = {"status": index["status"], "index_git_blob_sha1": index_blob,
                   "index_sha256": hashlib.sha256(raw).hexdigest(),
                   "index_bytes": len(raw), "files": len(records),
                   "packet_manifest_sha256": manifest_hash,
                   "original_run": config["collector_pin"]["run_id"],
                   "original_attempt": config["collector_pin"]["attempt"],
                   "original_job": config["job_id"],
                   "mathematical_acceptance": "none"}
        write_json(OUT / "summary.json", summary)
        print(json.dumps(summary, sort_keys=True), flush=True)
        code = 0
    except Exception as error:
        index["status"] = "failed-transport-no-proof-acceptance"
        index["error"] = type(error).__name__ + ": " + str(error)[:1024]
        write_json(OUT / "index.json", index)
        print(json.dumps({"status": index["status"], "error": index["error"],
                          "preserved_blob_count": len(index["files"])}, sort_keys=True), flush=True)
    return code


if __name__ == "__main__":
    sys.exit(main())
