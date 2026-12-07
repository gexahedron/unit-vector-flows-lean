"""Reviewed inline exporter control; dependency progress never grants acceptance."""
from __future__ import annotations

import base64
from datetime import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
from urllib.parse import urlencode

REPOSITORY = "gexahedron/unit-vector-flows-lean"
SOURCE = "e0c3591d69ed3b004d06b60526d035153b4f7655"
ABI = "46bc52e7df9951794fac271d46a5013a"
COMMON_SHA256 = "058834b6314028acea11e6f29a29b2f91796624c0554d73260ab5860d90f5b41"
CONTROL_PATH = ".github/workflows/trine-cache-export-6e3577.yml"
PRODUCER_CONTROL_PATH = ".github/workflows/trine-pins-6e3577.yml"
PRODUCER_CONTROL = "2b05b47aa1bdba141a65269c28fa575bdfe552f7"
PRODUCER_BLOB = "ff58ed1812b51fb4de3bdf50710b8121cc1a63fc"
PRODUCER_CONTROL_SHA256 = "b299372b18c7348c60474a12a32e768a44e9e2e5d4f67001021fba3de9ec37b9"
PRODUCER_HEAD = "bc908077c4f74ab2dca565c5132f11ad77503426"
PRODUCER_RUN = 47903016041
PRODUCER_ATTEMPT = 1
PRODUCER_JOB = 146920592195
PRODUCER_JOB_NAME = "equation-passage"
PRODUCER_ARTIFACT = 16107101846
PRODUCER_ARTIFACT_SHA256 = "60777d0dc86b43152459c857f9cd73e7b52215af8244e666cea69ea6efb62708"
CACHE_REF = "refs/pull/96/merge"
CACHE_KEY = f"lean-v1-{ABI}-{SOURCE}-{PRODUCER_RUN}-{PRODUCER_ATTEMPT}"
EXPECTED_IDENTITY = {
    "schema": "jain-lean-checkpoint-v1",
    "platform": "Linux",
    "architecture": "x86_64",
    "compiler_version": "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)",
    "compiler_sha256": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "lake_version": "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)",
    "configuration": {
        "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
        "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
        "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    },
}
ROOT = Path.cwd().resolve()
STATE = ROOT / ".lean-ci"
OUT = STATE / "cache-export-6e3577"
PROVENANCE = OUT / "provenance"
PORTABLE = OUT / "portable"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(name, value):
    target = PROVENANCE / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def api(path, raw=False):
    result = subprocess.check_output(
        ["gh", "api", "--method", "GET", "-H", "X-GitHub-Api-Version: 2022-11-28",
         f"repos/{REPOSITORY}/{path}"])
    return result if raw else json.loads(result)


def stamp(value):
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def verify_checkout():
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(head == SOURCE, "Checkout is not the fixed source pin")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], check=True)
    require(digest(ROOT / "tools/lean/ci.py") == COMMON_SHA256,
            "Common checkpoint implementation changed")
    for path, expected in EXPECTED_IDENTITY["configuration"].items():
        require(digest(ROOT / path) == expected, f"Configuration changed: {path}")
    require(not os.environ.get("JAIN_LEAN_CACHE"), "Unexpected external cache override")


def workflow(path, commit):
    require(re.fullmatch(r"[0-9a-f]{40}", commit), "Invalid workflow commit")
    response = api(f"contents/{path}?ref={commit}")
    require(response["path"] == path and response["encoding"] == "base64",
            "Unexpected workflow Contents response")
    content = base64.b64decode(response["content"].replace("\n", ""), validate=True)
    blob = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
    require(blob == response["sha"], "Workflow Git blob mismatch")
    return content, blob


def cache_metadata():
    response = api("actions/caches?" + urlencode({
        "key": CACHE_KEY, "per_page": 100}))
    require(response["total_count"] <= 100, "Cache response would require pagination")
    matches = [item for item in response["actions_caches"] if item["key"] == CACHE_KEY]
    require(len(matches) == 1 and matches[0]["ref"] == CACHE_REF,
            "Expected one repository-wide exact cache entry, scoped to PR96")
    result = matches[0]
    require(isinstance(result["id"], int) and result["id"] > 0,
            "Missing cache identity")
    require(isinstance(result["version"], str) and result["version"],
            "Missing cache version")
    require(result["size_in_bytes"] > 0, "Empty cache entry")
    return result


def producer_identity():
    return {
        "acceptance": "identity-only-no-proof-acceptance",
        "control_blob_sha": PRODUCER_BLOB,
        "control_commit": PRODUCER_CONTROL,
        "control_path": PRODUCER_CONTROL_PATH,
        "control_sha256": PRODUCER_CONTROL_SHA256,
        "event_commit": PRODUCER_CONTROL,
        "repository": REPOSITORY,
        "requested_source_commit": SOURCE,
        "run_attempt": str(PRODUCER_ATTEMPT),
        "run_id": str(PRODUCER_RUN),
        "source_commit": SOURCE,
        "workflow_ref": f"{REPOSITORY}/{PRODUCER_CONTROL_PATH}@{CACHE_REF}",
    }


def check_producer(run, job, log):
    require(run["id"] == PRODUCER_RUN and run["run_attempt"] == PRODUCER_ATTEMPT,
            "Wrong producer run/attempt")
    require(run["repository"]["full_name"] == REPOSITORY and
            run["head_repository"]["full_name"] == REPOSITORY,
            "Wrong producer repository")
    require(run["event"] == "pull_request" and run["path"] == PRODUCER_CONTROL_PATH
            and run["head_sha"] == PRODUCER_HEAD and run["status"] == "completed",
            "Producer run is not the fixed completed helper run")
    require(job["id"] == PRODUCER_JOB and job["run_id"] == PRODUCER_RUN and
            job["run_attempt"] == PRODUCER_ATTEMPT and job["head_sha"] == PRODUCER_HEAD
            and job["name"] == PRODUCER_JOB_NAME and job["status"] == "completed"
            and job["conclusion"] == "success", "Producer job identity/success mismatch")
    saves = [s for s in job["steps"] if s["name"] == "Preserve incremental progress"]
    require(len(saves) == 1 and saves[0]["status"] == "completed" and
            saves[0]["conclusion"] == "success", "Producer cache save did not succeed")
    records = []
    saved = []
    for line in log.decode("utf-8-sig").splitlines():
        parts = line.split(" ", 1)
        if len(parts) != 2:
            continue
        when, text = parts
        if text == f"Cache saved with key: {CACHE_KEY}":
            saved.append(when)
        try:
            value = json.loads(text)
        except (ValueError, TypeError):
            continue
        if isinstance(value, dict) and "control_blob_sha" in value:
            records.append(value)
    require(records == [producer_identity()], "Producer log identity does not match pin")
    require(len(saved) == 1, "Producer did not report one exact cache save")
    require(stamp(job["started_at"]) <= stamp(saved[0]) <= stamp(job["completed_at"]),
            "Cache-save timestamp outside producer job")
    return saved[0]


def prepare():
    verify_checkout()
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY and
            os.environ["GITHUB_EVENT_NAME"] == "pull_request" and
            os.environ["GITHUB_REF"] == CACHE_REF, "Wrong exporter repository/event/ref")
    require(os.environ["GITHUB_WORKFLOW_REF"] == f"{REPOSITORY}/{CONTROL_PATH}@{CACHE_REF}",
            "Wrong exporter workflow ref")
    require(os.environ["GITHUB_WORKFLOW_SHA"] == os.environ["CONTROL_SHA"],
            "Exporter workflow context and environment disagree")
    PROVENANCE.mkdir(parents=True, exist_ok=False)
    control, blob = workflow(CONTROL_PATH, os.environ["CONTROL_SHA"])
    (PROVENANCE / "executed-workflow.yml").write_bytes(control)
    shutil.copyfile(__file__, PROVENANCE / "executed-export-control.py")
    current = {
        "repository": REPOSITORY, "source_commit": SOURCE,
        "control_path": CONTROL_PATH, "control_commit": os.environ["CONTROL_SHA"],
        "control_blob_sha": blob, "control_sha256": hashlib.sha256(control).hexdigest(),
        "event_commit": os.environ["GITHUB_SHA"],
        "workflow_ref": os.environ["GITHUB_WORKFLOW_REF"],
        "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "common_driver_sha256": COMMON_SHA256,
        "acceptance": "dependency-progress-only-no-proof-acceptance",
    }
    write("executed-workflow-identity.json", current)
    original, original_blob = workflow(PRODUCER_CONTROL_PATH, PRODUCER_CONTROL)
    require(original_blob == PRODUCER_BLOB and
            hashlib.sha256(original).hexdigest() == PRODUCER_CONTROL_SHA256,
            "Original producer control changed")
    (PROVENANCE / "original-producer-workflow.yml").write_bytes(original)
    run = api(f"actions/runs/{PRODUCER_RUN}/attempts/{PRODUCER_ATTEMPT}")
    job = api(f"actions/jobs/{PRODUCER_JOB}")
    log = api(f"actions/jobs/{PRODUCER_JOB}/logs", raw=True)
    saved = check_producer(run, job, log)
    artifact = api(f"actions/artifacts/{PRODUCER_ARTIFACT}")
    require(artifact["id"] == PRODUCER_ARTIFACT and not artifact["expired"] and
            artifact["name"] == f"trine-6e3577-evidence-{SOURCE}-{PRODUCER_ATTEMPT}" and
            artifact["digest"] == "sha256:" + PRODUCER_ARTIFACT_SHA256 and
            artifact["workflow_run"]["id"] == PRODUCER_RUN and
            artifact["workflow_run"]["head_sha"] == PRODUCER_HEAD,
            "Original evidence artifact identity changed")
    cache = cache_metadata()
    require(stamp(job["started_at"]) <= stamp(cache["created_at"]) <=
            stamp(job["completed_at"]), "Cache entry was not created during the producer job")
    write("original-producer-run.json", run)
    write("original-producer-job.json", job)
    write("original-producer-artifact.json", artifact)
    write("original-producer-identity.json", producer_identity())
    write("original-producer-log-summary.json", {
        "sha256": hashlib.sha256(log).hexdigest(), "bytes": len(log),
        "identity": producer_identity(), "cache_saved_at": saved,
        "cache_saved_key": CACHE_KEY})
    write("cache-before-restore.json", cache)
    print(json.dumps({"exporter": current, "cache": cache}, sort_keys=True))


def compiler():
    verify_checkout()
    spec = importlib.util.spec_from_file_location("trine_export_common", ROOT / "tools/lean/ci.py")
    common = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = common
    spec.loader.exec_module(common)
    value = common.identity(ROOT)
    require(value == EXPECTED_IDENTITY and common.abi_key(value) == ABI,
            "Compiler/platform/configuration identity differs from fixed producer")
    return value


def record_compiler():
    write("compiler-identity.json", compiler())


def pack():
    require(os.environ["CACHE_HIT"] == "true" and
            os.environ["CACHE_MATCHED_KEY"] == CACHE_KEY and
            os.environ["CACHE_PRIMARY_KEY"] == CACHE_KEY,
            "Cache action did not restore the exact fixed key")
    current = compiler()
    require(current == json.loads((PROVENANCE / "compiler-identity.json").read_text()),
            "Compiler identity changed after restore")
    before = json.loads((PROVENANCE / "cache-before-restore.json").read_text())
    after = cache_metadata()
    stable = ("id", "ref", "key", "version", "created_at", "size_in_bytes")
    require({k: before[k] for k in stable} == {k: after[k] for k in stable},
            "Exact cache identity changed during restore")
    write("cache-after-restore.json", after)
    cache = STATE / "cache" / ABI
    require(cache.is_dir() and not cache.is_symlink(), "Missing restored ABI cache")
    entries = {}
    for path in sorted(cache.rglob("*")):
        require(not path.is_symlink(), "Restored cache contains a symlink")
        if path.is_file():
            entries["cache/" + path.relative_to(STATE / "cache").as_posix()] = path.stat().st_size
        else:
            require(path.is_dir(), "Restored cache contains a special file")
    total = sum(entries.values())
    require(entries and 0 < total < 64 * 1024**3, "Invalid restored cache size")
    free = shutil.disk_usage(ROOT).free
    require(free >= total * 2 + 2 * 1024**3, "Insufficient disk reserve for portable checkpoint")
    require(not (STATE / "runs").exists(), "Exporter unexpectedly contains proof run outputs")
    PORTABLE.mkdir(parents=True, exist_ok=False)
    archive = PORTABLE / "checkpoint.tar.gz"
    command = [sys.executable, "tools/lean/ci.py", "pack", str(archive)]
    result = subprocess.check_output(command, text=True)
    packed = json.loads(result)
    require(packed["sha256"] == digest(archive) and packed["bytes"] == archive.stat().st_size
            and packed["files"] == len(entries), "Common pack summary mismatch")
    with tarfile.open(archive, "r|gz") as tar:
        first = tar.next()
        require(first is not None and first.name == "checkpoint.json" and first.isfile()
                and first.size < 64 * 1024**2, "Missing bounded checkpoint metadata")
        metadata_bytes = tar.extractfile(first).read()
    metadata = json.loads(metadata_bytes)
    producer = {key: os.environ.get(key) for key in (
        "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
        "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME", "GITHUB_SHA")}
    require(metadata["schema"] == EXPECTED_IDENTITY["schema"] and
            metadata["identity"] == current and metadata["source_commit"] == SOURCE and
            metadata["producer"] == producer and
            metadata["acceptance"] == "cache-and-progress-only" and
            set(metadata["files_sha256"]) == set(entries), "Checkpoint metadata mismatch")
    require(all(re.fullmatch(r"[0-9a-f]{64}", value)
                for value in metadata["files_sha256"].values()), "Invalid file inventory hash")
    require(compiler() == current, "Compiler identity changed during checkpoint export")
    verify_checkout()
    control = json.loads((PROVENANCE / "executed-workflow-identity.json").read_text())
    summary = {
        "acceptance": "dependency-progress-only-no-proof-acceptance",
        "source_commit": SOURCE, "abi": ABI, "compiler_identity": current,
        "common_driver_sha256": COMMON_SHA256, "command": command,
        "checkpoint": packed, "metadata_sha256": hashlib.sha256(metadata_bytes).hexdigest(),
        "unpacked_bytes": total, "free_bytes_before_pack": free,
        "cache": after, "original_producer_identity": producer_identity(),
        "exporter_identity": control,
    }
    write("export-summary.json", summary)
    (PORTABLE / "producer-summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    (PORTABLE / "checkpoint.tar.gz.sha256").write_text(packed["sha256"] + "  checkpoint.tar.gz\n")
    print(json.dumps(summary, sort_keys=True))


def finalize():
    artifact = {key: os.environ.get(key, "") for key in (
        "PORTABLE_ARTIFACT_ID", "PORTABLE_ARTIFACT_URL", "PORTABLE_ARTIFACT_DIGEST")}
    write("portable-artifact.json", artifact)
    require(not any(path.is_symlink() for path in PROVENANCE.rglob("*")),
            "Provenance contains a symlink")
    files = {path.relative_to(PROVENANCE).as_posix(): {
        "sha256": digest(path), "bytes": path.stat().st_size}
        for path in sorted(PROVENANCE.rglob("*"))
        if path.is_file() and path.name != "inventory.json"}
    require(len(files) <= 20 and sum(item["bytes"] for item in files.values()) <= 2 * 1024**2,
            "Provenance export exceeds its small fixed bound")
    write("inventory.json", {"files": files,
          "acceptance": "dependency-progress-only-no-proof-acceptance"})


if __name__ == "__main__":
    {"prepare": prepare, "compiler": record_compiler, "pack": pack,
     "finalize": finalize}[sys.argv[1]]()
