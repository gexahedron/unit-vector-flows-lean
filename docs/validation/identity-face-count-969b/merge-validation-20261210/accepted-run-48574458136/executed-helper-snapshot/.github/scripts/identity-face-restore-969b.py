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
BRANCH = "codex/pr262-bounded-check-20261210-codex"
DONOR_BRANCH = "codex/identity-face-check-20261210-969b"
DONOR_RUN = 48540325453
DONOR_ARTIFACT = 16405536736
DONOR_SOURCE = "a12d704ca6acfa7f1b806e1fa334b091135061a1"
DONOR_HELPER = "7448ac2067c0d9d643cdb03e47f7547d2418c246"
DONOR_INNER_SHA = "0323d745703e4f98d91a2eed5f9aad613c179fdc2cf2aa601bb06afcc6be9fdd"
DONOR_INNER_BYTES = 3655747283
DONOR_BYTES = 3655747641
DONOR_SHA = "fc270efe24dd4f17c3c1e0a7b936ca6b5ba5d38d42321385009b20102b358ac6"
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


def progress_artifact(output, artifact_id, name, size, digest, filename):
    endpoint = "repos/" + REPOSITORY
    metadata = api(f"{endpoint}/actions/artifacts/{artifact_id}")
    expected = {"id": artifact_id, "name": name, "expired": False,
                "size_in_bytes": size, "digest": "sha256:" + digest}
    require(all(metadata.get(k) == v for k, v in expected.items()),
            "Pinned progress-evidence artifact identity differs")
    require(metadata.get("workflow_run", {}).get("id") == DONOR_RUN and
            metadata.get("workflow_run", {}).get("head_sha") == DONOR_HELPER,
            "Progress-evidence producer differs")
    path = output / filename
    with path.open("xb") as stream:
        subprocess.run(["gh", "api", "--method", "GET",
                        f"{endpoint}/actions/artifacts/{artifact_id}/zip"],
                       stdout=stream, check=True, timeout=300)
    require(path.stat().st_size == size and sha(path) == digest,
            "Pinned progress-evidence ZIP hash differs")
    return path


def inspect_failed_progress(evidence, status):
    """Accept only the exact original V2 diagnostic and successful pack report.

    These checks qualify reusable cache progress, never a proof result. The
    current source must still pass native import qualification and fresh Audit.
    """
    require(sha(evidence) == "dde1243eedb7e808d44570191cb7e8cbff078dbe7283272ee2cdff66c9b02559",
            "Original V2 evidence hash differs")
    require(sha(status) == "f3a248a29cf16c2331cf81aac53130ddcee9ecee70d22570a08e5e4b4d2f0ed6",
            "Original V2 checkpoint-status hash differs")
    prefix = "identity-face-969b/proof-evidence/"
    with zipfile.ZipFile(evidence) as archive:
        infos = archive.infolist()
        require(len(infos) == 59 and len({i.filename for i in infos}) == 59 and
                sum(i.file_size for i in infos) == 15406607,
                "Original V2 diagnostic inventory differs")
        for info in infos:
            name = PurePosixPath(info.filename)
            require(not name.is_absolute() and ".." not in name.parts and
                    name.as_posix() == info.filename and "\\" not in info.filename and
                    not info.flag_bits & 1 and not stat.S_ISLNK(info.external_attr >> 16),
                    "Invalid original diagnostic member")
        require(archive.testzip() is None, "Original diagnostic CRC failed")
        guard_bytes = archive.read(prefix + "guard.json")
        control_bytes = archive.read("helper/ci/cache-transport/identity-face-969b.json")
        require(hashlib.sha256(guard_bytes).hexdigest() ==
                "3082dc830aae0475235473f73e0aaf0d821306af11140fec40e852414f8e7a07",
                "Original diagnostic guard differs")
        require(hashlib.sha256(control_bytes).hexdigest() ==
                "14e7d0b3e5261ca3e4e2c3e3f34f25b6666b862fb17cfd79145d97415576f1fd",
                "Original diagnostic source control differs")
        guard, control = json.loads(guard_bytes), json.loads(control_bytes)
        require(guard["source_commit"] == control["source_commit"] == DONOR_SOURCE and
                guard["status"] == "compiler-failed" and guard["exit_code"] == 1 and
                guard["inputs_stable"] is True and guard["full_fresh"]["status"] == "not-run" and
                guard["acceptance"] == "incremental-feedback-only-full-action-unchecked",
                "Original failed-run acceptance boundary differs")
        require(guard["source_sha256"] == {m: r["sha256"] for m, r in control["modules"].items()} and
                guard["source_git_blobs"] == {m: r["git_blob"] for m, r in control["modules"].items()},
                "Original source binding differs")
        require(guard["identity"]["compiler_sha256"] == COMPILER,
                "Original compiler differs")
        stages = control["warmup_stages"]
        require([len(s["modules"]) for s in stages] == [17, 15] and len(guard["warmups"]) == 2,
                "Original bounded dependency frontier differs")
        probes = {p["name"]: p for p in guard["probes"]}
        accepted = []
        for stage, result in zip(stages, guard["warmups"]):
            label = "stage-" + stage["name"]
            require(result["name"] == label and result["roots"] == sorted(stage["modules"]) and
                    result["status"] == "passed" and result["exit_code"] == 0 and not result["fresh"],
                    "Original dependency stage did not pass")
            require(probes[label]["exit_code"] == 0 and
                    hashlib.sha256(archive.read(prefix + "probes/" + label + ".log")).hexdigest()
                    == probes[label]["log_sha256"], "Original native boundary probe differs")
            plan_bytes = archive.read(prefix + "plans/" + label + ".json")
            require(hashlib.sha256(plan_bytes).hexdigest() == result["plan_sha256"] and
                    hashlib.sha256(archive.read(prefix + "logs/" + label + "-build.log")).hexdigest()
                    == result["log_sha256"], "Original common-controller evidence differs")
            plan = json.loads(plan_bytes)
            require(plan["source_commit"] == DONOR_SOURCE and plan["roots"] == result["roots"] and
                    plan["source_sha256"] == {m: guard["source_sha256"][m] for m in result["roots"]},
                    "Original planned dependency inputs differ")
            run = PurePosixPath(result["common_latest"]["run"]).name
            require(re.fullmatch(r"[0-9]+", run) is not None, "Invalid original run identifier")
            summary = json.loads(archive.read(prefix + "state/runs/" + run + "/summary.json"))
            require(summary["status"] == "incremental-build-passed" and summary["exit_code"] == 0 and
                    summary["plan"] == plan, "Original native stage summary differs")
            accepted.extend(result["roots"])
        owned = {r["module"] for r in guard["owned_results"] if r["status"] == "passed"}
        require(owned == {"JainFirst.Unconditional.ContinuationIdentityFace.PrescribedNormalizer",
                          "JainFirst.Unconditional.ContinuationIdentityFace.Weights"},
                "Original incremental owned results differ")
    with zipfile.ZipFile(status) as archive:
        require(set(archive.namelist()) == {"checkpoint-pack.json", "checkpoint-pack.log", "guard.json"} and
                archive.testzip() is None, "Original checkpoint-status inventory differs")
        pack = json.loads(archive.read("checkpoint-pack.json"))
        require(archive.read("guard.json") == guard_bytes and pack["source_commit"] == DONOR_SOURCE and
                pack["status"] == "packed" and pack["exit_code"] == 0 and
                pack["archive_bytes"] == DONOR_INNER_BYTES and pack["archive_sha256"] == DONOR_INNER_SHA,
                "Original checkpoint pack evidence differs")
    return {"schema": "identity-face-pinned-failed-donor-progress/v1",
            "source_commit": DONOR_SOURCE, "run": DONOR_RUN, "attempt": 1,
            "helper_commit": DONOR_HELPER, "qualified_dependency_roots": sorted(accepted),
            "incremental_owned_roots": sorted(owned), "original_guard": guard,
            "original_control": control, "original_checkpoint_pack": pack,
            "acceptance": "authenticated native dependency progress only; no inherited fresh Audit"}


def verify_failed_progress(work, output):
    evidence = progress_artifact(output, 16405526229,
        "identity-face-969b-evidence-48540325453-1", 4924176,
        "dde1243eedb7e808d44570191cb7e8cbff078dbe7283272ee2cdff66c9b02559",
        "donor-progress-evidence.zip")
    status = progress_artifact(output, 16405442001,
        "identity-face-969b-status-48540325453-1", 9540,
        "f3a248a29cf16c2331cf81aac53130ddcee9ecee70d22570a08e5e4b4d2f0ed6",
        "donor-progress-status.zip")
    write(output / "donor-progress-validation.json", inspect_failed_progress(evidence, status))


def prepare_donor(source, work, output):
    # This one pinned failed producer qualified all32 dependency roots and
    # two incremental owned roots. Its original evidence is checked below;
    # no fresh Audit passed and no mathematical acceptance is inherited.
    donor = {
        "run": DONOR_RUN, "artifact": DONOR_ARTIFACT, "source": DONOR_SOURCE,
        "head": DONOR_HELPER, "branch": DONOR_BRANCH,
        "workflow": ".github/workflows/identity-face-check-969b.yml",
        "conclusion": "failure", "name": "identity-face-969b-checkpoint-48540325453-1",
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
    verify_failed_progress(work, output)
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
