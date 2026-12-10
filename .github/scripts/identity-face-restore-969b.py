#!/usr/bin/env python3
"""Transport authenticated native Lake cache entries; never compile project sources."""
from __future__ import annotations

import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import time
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/identity-face-check-20261210-969b"
DONOR_RUN = 48525338043
DONOR_ARTIFACT = 16398279125
DONOR_SOURCE = "2a2f3e7872c69b925ab55e7051879c1602fb64f5"
DONOR_HELPER = "7b01294632671a39873a09c6ac104b09c17b907c"
DONOR_INNER_SHA = "7aef0dfeea692f923f0db5e7cf57e2f33d47f684bdf73f86fbf28e5e687db1b9"
DONOR_INNER_BYTES = 3661353417
DONOR_BYTES = 3661353775
DONOR_SHA = "e778d9397ffa53aef1548a8eb43edf4ee2a98d0ce7faeb250f56d911105900cc"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ABI = "46bc52e7df9951794fac271d46a5013a"
CONFIG = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
}
def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(encoded(value))


def api(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", "--method", "GET", endpoint]))


def prepare_donor(source, work, output):
    # V14 completed exact 15-root-plus-Audit checks on its own source.
    # The native donor is acceleration only for this distinct contribution.
    donor = {
        "run": DONOR_RUN, "artifact": DONOR_ARTIFACT, "source": DONOR_SOURCE,
        "head": DONOR_HELPER, "branch": "codex/identity-cache-transport-20261210-aa863",
        "workflow": ".github/workflows/identity-cache-export-aa863.yml",
        "conclusion": "success", "name": "identity-cache-aa863-native-checkpoint-48525338043-1",
        "bytes": DONOR_BYTES, "sha256": DONOR_SHA,
        "inner_bytes": DONOR_INNER_BYTES, "inner_sha256": DONOR_INNER_SHA,
    }
    label = "donor"
    endpoint = "repos/" + REPOSITORY
    run = api(f"{endpoint}/actions/runs/{donor['run']}/attempts/1")
    expected_run = {"id": donor["run"], "run_attempt": 1, "event": "push", "status": "completed",
                    "conclusion": donor["conclusion"], "head_sha": donor["head"],
                    "head_branch": donor["branch"], "path": donor["workflow"]}
    require(all(run.get(k) == v for k, v in expected_run.items()), "Donor run identity/status changed")
    require(all(run.get(k, {}).get("full_name") == REPOSITORY for k in ("repository", "head_repository")),
            "Donor repository changed")
    artifact = api(f"{endpoint}/actions/artifacts/{donor['artifact']}")
    expected_artifact = {"id": donor["artifact"], "name": donor["name"], "expired": False,
                         "size_in_bytes": donor["bytes"], "digest": "sha256:" + donor["sha256"]}
    require(all(artifact.get(k) == v for k, v in expected_artifact.items()), "Donor artifact metadata changed")
    require(artifact.get("workflow_run", {}).get("id") == donor["run"] and
            artifact.get("workflow_run", {}).get("head_sha") == donor["head"], "Donor producer differs")
    require(shutil.disk_usage(work).free >= 2 * donor["bytes"] + 13 * GIB,
            "Insufficient disposable runner disk for the authenticated donor")
    outer = work / (label + ".zip")
    with outer.open("xb") as stream:
        subprocess.run(["gh", "api", "--method", "GET", f"{endpoint}/actions/artifacts/{donor['artifact']}/zip"],
                       stdout=stream, check=True, timeout=900)
    require(outer.stat().st_size == donor["bytes"] and sha(outer) == donor["sha256"],
            "Donor ZIP integrity differs")
    checkpoint = work / (label + "-checkpoint.tar.gz")
    with zipfile.ZipFile(outer) as archive:
        infos = archive.infolist()
        require(len(infos) == 2 and {i.filename for i in infos} == {"checkpoint.tar.gz", "checkpoint.sha256"},
                "Unexpected donor ZIP inventory")
        require(all(not i.is_dir() and not i.flag_bits & 1 and
                    stat.S_IFMT(i.external_attr >> 16) in (0, stat.S_IFREG) for i in infos),
                "Unexpected donor ZIP member type")
        require(archive.getinfo("checkpoint.sha256").file_size < 256 and
                archive.getinfo("checkpoint.tar.gz").file_size == donor["inner_bytes"], "Wrong donor member size")
        fields = archive.read("checkpoint.sha256").decode("ascii").split()
        require(len(fields) == 2 and fields[1] == "checkpoint.tar.gz" and
                re.fullmatch(r"[0-9a-f]{64}", fields[0]) is not None, "Invalid checkpoint checksum")
        with archive.open("checkpoint.tar.gz") as stream, checkpoint.open("xb") as target:
            shutil.copyfileobj(stream, target, 1024 * 1024)
    outer.unlink()
    require(checkpoint.stat().st_size == donor["inner_bytes"] and
            fields[0] == donor["inner_sha256"] and sha(checkpoint) == donor["inner_sha256"],
            "Checkpoint size/digest differs from the authenticated producer")
    with tarfile.open(checkpoint, "r|gz") as archive:
        first = archive.next()
        require(first is not None and first.name == "checkpoint.json" and first.isfile() and
                first.size <= 64 * 1024**2, "Unexpected initial checkpoint marker")
        marker_bytes = archive.extractfile(first).read()
        marker = json.loads(marker_bytes)
    require(marker.get("schema") == "jain-lean-checkpoint-v1" and
            marker.get("source_commit") == donor["source"] and marker.get("acceptance") == "cache-and-progress-only",
            "Donor marker contract differs")
    require(marker["producer"] == {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(donor["run"]),
            "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": donor["head"],
            "GITHUB_WORKFLOW_SHA": donor["head"]}, "Donor marker producer differs")
    sys.path.insert(0, str(source / "tools/lean"))
    import ci
    identity = ci.identity(source)
    require(marker["identity"] == identity and identity["compiler_sha256"] == COMPILER and
            ci.abi_key(identity) == ABI, "Compiler/platform/configuration identity differs")
    (output / (label + "-checkpoint.json")).write_bytes(marker_bytes)
    write(output / (label + ".json"), {"run": expected_run, "artifact": expected_artifact,
          "checkpoint_sha256": fields[0], "checkpoint_bytes": checkpoint.stat().st_size,
          "source_commit": donor["source"], "dependency_progress_only": True,
          "prior_job_conclusion": donor["conclusion"],
          "marker_sha256": hashlib.sha256(marker_bytes).hexdigest()})
    cache = work / "cache"
    # The unchanged common restorer checks all member hashes and rejects any
    # conflicting pre-existing destination before it modifies the cache.
    subprocess.run([sys.executable, "tools/lean/local_ci.py", "--cache-dir", str(cache),
                    "--state", str(work / "state"), "restore", str(checkpoint), "--sha256", fields[0]],
                   cwd=source, check=True, timeout=1200)
    checkpoint.unlink()
    return marker, cache


GIB = 1024**3


def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
            os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
            "Wrong helper repository/branch")
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    source = workspace / "source"
    control = json.loads((workspace / "helper/ci/cache-transport/identity-face-969b.json").read_text())
    require(control["schema"] == "identity-face-bounded-compiler-control-969b/v1",
            "Wrong control schema")
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
            == control["source_commit"], "Current source snapshot differs")
    require(all(sha(source / name) == digest for name, digest in CONFIG.items()),
            "Pinned configuration/controller differs")
    output = workspace / "identity-face-969b"
    output.mkdir(exist_ok=False)
    work = Path(os.environ["RUNNER_TEMP"]) / "identity-face-969b"
    work.mkdir(exist_ok=False)
    try:
        marker, cache = prepare_donor(source, work, output)
        subprocess.run(["lake", "--keep-toolchain", "env", "true"], cwd=source,
                       check=True, timeout=1200)
        require(all(sha(source / name) == digest for name, digest in CONFIG.items()),
                "Dependency setup modified pins")
        manifest = json.loads((source / "lake-manifest.json").read_text())
        package_heads = {}
        for package in manifest["packages"]:
            path = source / ".lake/packages" / package["name"]
            head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
            require(head == package["rev"], "Locked package revision differs: " + package["name"])
            package_heads[package["name"]] = head
        write(output / "restore-ready.json", {
            "source_commit": control["source_commit"], "abi_key": ABI,
            "identity": marker["identity"], "donor_run": DONOR_RUN,
            "donor_artifact": DONOR_ARTIFACT, "package_heads": package_heads,
            "acceptance": "authenticated native cache restore only; no proof acceptance"})
    except Exception as error:
        write(output / "failure.json", {"error": str(error), "acceptance": "none"})
        raise


if __name__ == "__main__":
    main()
