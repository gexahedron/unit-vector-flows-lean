#!/usr/bin/env python3
"""Fixed-donor transport preflight for one inactive continuation retry.

This script never extracts a checkpoint member, runs Lean, or accepts a proof.
The unchanged common ci.py restore command owns all checkpoint restoration.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tarfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
BASE = "9f6a9fbbf2a37484e4e6b55f24ac43366acc616f"
BRANCH = "codex/continuation-preglue-checkpoint-parallel-69a1"
WORKFLOW = ".github/workflows/lean-ci.yml"
SCRIPT = "tools/lean/continuation_preglue_retry_preflight_69a1.py"
CONFIG = "ci/lean/continuation-preglue-checkpoint-retry-69a1.json"
CONTRIBUTION = "ci/lean/contributions/continuation-preglue-closeness-20261210-69a1.json"
ACTION = "continuation-maps--breaking-preglue-closeness"
PREFIX = "JainFirst.Unconditional.ContinuationPreglueCloseness."
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PRIMARY_RUN = 48492787649
PRIMARY_JOB = 148967553093
DONOR = {
    "run": 48488734682, "attempt": 1, "job": 148956565714,
    "head": "6ebf65e5d6761524f9e7d0ca18dfdc70911cae73",
    "compiled_source": "a1a9ec2aa5315e53bcf4d04d9edf26096369bdf2",
    "artifact": 16375115929, "artifact_name": "lean-checkpoint-1",
    "zip_bytes": 3363072227,
    "zip_sha256": "4a58251e76ff97611da3a6e67800a1908feb9021a37358c3494d707307b86aaa",
    "tar_bytes": 3363071869,
    "tar_sha256": "12237faba88398b11aaea4962813dbe617cd192ebae924e88568e387988e2f32",
    "inventory_files": 94695, "log_bytes": 177833,
    "log_sha256": "b8a08a23fa853f644e1cfcc854732b33a840f081cb621cad7f273581f7917961",
}
SHORT_HASHES = {
    "EnergyExhaustion": "35b17c458894fa4d11199407641135925b6480d9f40a4f8ebc3fa4f5816996e4",
    "NativeResidual": "5824edfa9a457a653f6a5de7cda52da39f24a762e242a3c1450b928d16b01197",
    "Readings": "40288e8ead6666436d91df4a56d5ef9bb230a323d799bec307fd2e5f1e2961f5",
    "TwoLevelControl": "3c41ecb6da663175fd606908ee397a54a583e557edfa0b79f969b83008bab9a2",
    "NativeControl": "c18c3244cda0d8a658df881ef80db9897ba4f0b51d8869fde3ae6194f4df111f",
    "NormalizedControl": "0d9641902dcb058821a9469d8b3b0c440144aa91a677c512e25ec2cd8fc33552",
    "PreglueValues": "85e340a863d9b8596113fd2e22b36997060e80719d0e9ea5976f0e6ed9e84c51",
    "Windows": "d90989ccc30c8fddcf414e75b3307afaeaea1e330966555a39a7b84c834e3135",
    "NativeComparison": "490296ebde80751331974ae8216831fc2216e8499f14fb0b5af0e964d753fd16",
    "NativeConfinement": "32bb803e60962fec5a4950c69d8ed91f77d8022266f6d5221436743e26288eec",
    "CompactControl": "715103f9d1c956f41b5512a01639ef1d2476a57feeb66d29fb2a85881b313ca2",
    "MovingControl": "b6e806b36284d9a823fd0aa57c9c4caebd3929a04e1f079c8dfd1ea5840f090c",
    "PaperControl": "ddc3dc21b7a3492c3b1895c75775c7609f2c5ae8a37ece788de1d44cf82d340a",
    "NativeProperty": "fda9543b25d4ef8d1d59a96279722ddd4d1f16d27cb3855d43d519bf2ea65575",
    "Paper": "72cadf8c51dbb435a735bb4af2aab1010e0697954c4dac8088981660a93f2574",
    "OriginalConvergence": "d4a548cb825de34eaf129108646be851a10e693cee6e8bba0b0d41cc6c168926",
    "Audit": "60ec822e96fa67e74639d8fb65302599a27a819df5c06b368cdd4ac617c43b0d",
}
FIXED_FILES = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    CONTRIBUTION: "39725cebac95797f0dbac26c6b81dbff3a13549e6bbfdd9e38fdf2642f0ddf19",
    "docs/validation/continuation-preglue-closeness-69a1/source-review-paper_review.md": "67685915649370bdae8217bdf459a29d0fa17bde8fad23ba28b3d0b03f3b1ecb",
    "docs/validation/continuation-preglue-closeness-69a1/source-review-frontier.md": "8aa36f04f8d7cb1369fa52208eb830d9ac98d5d55218192444bf80cedcd87306",
}


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo).decode().strip()


def check_source(repo):
    head = git(repo, "rev-parse", "HEAD")
    require(re.fullmatch(r"[0-9a-f]{40}", head), "Invalid source HEAD")
    require(git(repo, "rev-list", "--parents", "-n", "1", "HEAD").split() == [head, BASE],
            "Retry must be one isolated commit directly on the reviewed proof head")
    expected_changes = {"M\t" + WORKFLOW, "A\t" + SCRIPT, "A\t" + CONFIG}
    require(set(git(repo, "diff", "--no-renames", "--name-status", BASE, head).splitlines()) == expected_changes,
            "Retry commit changes paths outside the reviewed workflow/preflight/config")
    require(not git(repo, "diff", "--name-only", "HEAD", "--"), "Tracked source changed after checkout")
    for name, expected in {**FIXED_FILES, **{
            (PREFIX + n).replace(".", "/") + ".lean": h for n, h in SHORT_HASHES.items()}}.items():
        path = repo / name
        require(path.is_file() and not path.is_symlink() and sha(path) == expected,
                "Reviewed proof/controller/source review changed: " + name)
    for name in (WORKFLOW, SCRIPT, CONFIG):
        path = repo / name
        require(path.is_file() and not path.is_symlink(), "Invalid helper source: " + name)
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and os.environ.get("GITHUB_SHA") == head
            and os.environ.get("GITHUB_WORKFLOW_SHA") == head,
            "Actual GitHub helper identity differs; no identity overrides are supported")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        require(re.fullmatch(r"[1-9][0-9]*", os.environ.get(key, "")), "Missing real producer identity")
    return head


def download(endpoint, path, limit, raw=False):
    require(endpoint.startswith("repos/" + REPOSITORY + "/actions/"), "Unexpected API destination")
    path.parent.mkdir(parents=True, exist_ok=True)
    args = ["gh", "api", "--hostname", "github.com", "--method", "GET"]
    if raw:
        args.append("--allow-escape-sequences")
    args.append(endpoint)
    # gh owns GitHub's authenticated redirect handling; tokens are never placed
    # in a URL/header or forwarded by this script to a storage origin.
    with path.open("xb") as outgoing:
        process = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        try:
            copied = 0
            while block := process.stdout.read(1024 * 1024):
                copied += len(block)
                require(copied <= limit, "Provider response exceeds its pinned bound")
                outgoing.write(block)
            require(process.wait() == 0, "GitHub API request failed: " + endpoint)
        finally:
            if process.poll() is None:
                process.kill()
                process.wait()


def api(endpoint, path):
    download(endpoint, path, 4 * 1024**2)
    return json.loads(path.read_text())


def check_run(data, run, head, failures):
    require(all(data.get(k) == v for k, v in {
        "id": run, "run_attempt": 1, "head_sha": head, "path": WORKFLOW,
        "event": "pull_request", "status": "completed",
    }.items()) and data.get("conclusion") in failures, "Original run identity/conclusion differs")
    require(data.get("repository", {}).get("full_name") == REPOSITORY
            and data.get("head_repository", {}).get("full_name") == REPOSITORY,
            "Original run belongs to another repository")


def active_primary(evidence, label):
    primary = api(f"repos/{REPOSITORY}/actions/runs/{PRIMARY_RUN}/attempts/1", evidence / (label + "-run.json"))
    require(all(k in primary and primary[k] == v for k, v in {
        "id": PRIMARY_RUN, "run_attempt": 1, "head_sha": BASE, "path": WORKFLOW,
        "event": "pull_request", "status": "in_progress", "conclusion": None,
    }.items()), "Original primary has finished or differs; independent review is required")
    require(primary.get("repository", {}).get("full_name") == REPOSITORY
            and primary.get("head_repository", {}).get("full_name") == REPOSITORY,
            "Original primary belongs to another repository")
    job = api(f"repos/{REPOSITORY}/actions/jobs/{PRIMARY_JOB}", evidence / (label + "-job.json"))
    require(all(k in job and job[k] == v for k, v in {
        "id": PRIMARY_JOB, "run_id": PRIMARY_RUN, "run_attempt": 1,
        "head_sha": BASE, "status": "in_progress", "conclusion": None,
    }.items()), "Original primary job has finished or differs; independent review is required")
    steps = [s for s in job.get("steps", []) if s.get("name") == "Incremental build and scoped fresh checks"]
    require(len(steps) == 1 and "conclusion" in steps[0] and steps[0].get("status") == "in_progress"
            and steps[0].get("conclusion") is None,
            "Original primary build is no longer in progress; independent review is required")
    return steps[0]


def provider_time(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", value),
            "Missing canonical GitHub provider timestamp")
    return datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)


def preflight(repo):
    config = json.loads((repo / CONFIG).read_text())
    require(config == {
        "schema": "continuation-preglue-checkpoint-retry-69a1/v1",
        "ready": True, "activation_reason": "in-progress-primary-after-90-minutes",
    }, "INACTIVE: activation requires separately reviewed ready=true and a provider-bound 90-minute active primary")
    head = check_source(repo)
    state = repo / ".lean-ci"
    require(not (repo / ".lake").exists() and not (state / "cache").exists()
            and not (state / "runs").exists() and not state.is_symlink(),
            "Retry requires fresh isolated project/cache state")
    evidence, transport = state / "retry-preflight", state / "retry-transport"
    require(not evidence.exists() and not transport.exists(), "Preflight output already exists")
    evidence.mkdir(parents=True)
    transport.mkdir()
    version = subprocess.check_output(["gh", "--version"])
    api_help = subprocess.check_output(["gh", "api", "--help"])
    require(len(version) <= 64 * 1024 and len(api_help) <= 64 * 1024, "Oversize GitHub CLI capability output")
    (evidence / "gh-version.txt").write_bytes(version)
    (evidence / "gh-api-help.txt").write_bytes(api_help)
    require(b"--allow-escape-sequences" in api_help,
            "Installed gh api lacks required raw-byte escape-sequence capability; no provider downloads attempted")
    build_step = active_primary(evidence, "primary")
    helper_id = int(os.environ["GITHUB_RUN_ID"])
    helper_attempt = int(os.environ["GITHUB_RUN_ATTEMPT"])
    helper = api(f"repos/{REPOSITORY}/actions/runs/{helper_id}/attempts/{helper_attempt}", evidence / "actual-helper-run.json")
    require(all(k in helper and helper[k] == v for k, v in {
        "id": helper_id, "run_attempt": helper_attempt, "head_sha": head,
        "head_branch": BRANCH, "path": WORKFLOW, "event": "push",
        "status": "in_progress", "conclusion": None,
    }.items()), "The genuine helper provider identity differs")
    require(all(helper.get(k, {}).get("full_name") == REPOSITORY
                and helper[k].get("id") == REPOSITORY_ID for k in ("repository", "head_repository")),
            "Helper provider repositories differ")
    elapsed = (provider_time(helper.get("created_at")) - provider_time(build_step.get("started_at"))).total_seconds()
    require(elapsed >= 90 * 60, "The genuine helper was created before the primary build's 90-minute threshold")
    donor_run = api(f"repos/{REPOSITORY}/actions/runs/{DONOR['run']}/attempts/1", evidence / "donor-run.json")
    check_run(donor_run, DONOR["run"], DONOR["head"], {"failure"})
    latest = api(f"repos/{REPOSITORY}/actions/runs/{DONOR['run']}", evidence / "donor-latest-run.json")
    check_run(latest, DONOR["run"], DONOR["head"], {"failure"})
    jobs = api(f"repos/{REPOSITORY}/actions/runs/{DONOR['run']}/attempts/1/jobs?per_page=100", evidence / "donor-jobs.json")
    require(jobs.get("total_count") == len(jobs.get("jobs", [])) == 1, "Unexpected donor job inventory")
    job = jobs["jobs"][0]
    require(all(job.get(k) == v for k, v in {
        "id": DONOR["job"], "run_id": DONOR["run"], "run_attempt": 1,
        "head_sha": DONOR["head"], "status": "completed", "conclusion": "failure", "name": "lean",
    }.items()), "Donor job differs")
    listing = api(f"repos/{REPOSITORY}/actions/runs/{DONOR['run']}/artifacts?per_page=100", evidence / "donor-artifacts.json")
    require(listing.get("total_count") == len(listing.get("artifacts", [])), "Truncated donor artifact inventory")
    selected = [a for a in listing["artifacts"] if a.get("name") == DONOR["artifact_name"]]
    require(len(selected) == 1, "Missing or ambiguous donor checkpoint")
    artifact = selected[0]
    require(all(artifact.get(k) == v for k, v in {
        "id": DONOR["artifact"], "name": DONOR["artifact_name"], "expired": False,
        "size_in_bytes": DONOR["zip_bytes"], "digest": "sha256:" + DONOR["zip_sha256"],
    }.items()), "Donor artifact metadata differs")
    require(all(artifact.get("workflow_run", {}).get(k) == v for k, v in {
        "id": DONOR["run"], "head_sha": DONOR["head"],
        "repository_id": REPOSITORY_ID, "head_repository_id": REPOSITORY_ID,
    }.items()), "Donor artifact provenance differs")
    log = evidence / "donor-job.log"
    download(f"repos/{REPOSITORY}/actions/jobs/{DONOR['job']}/logs", log, DONOR["log_bytes"], True)
    require(log.stat().st_size == DONOR["log_bytes"] and sha(log) == DONOR["log_sha256"], "Donor raw job log differs")
    before_transfer = active_primary(evidence, "primary-before-transfer")
    require(before_transfer.get("started_at") == build_step.get("started_at"), "Original active build step changed")
    archive_zip = transport / "checkpoint.zip"
    download(f"repos/{REPOSITORY}/actions/artifacts/{DONOR['artifact']}/zip", archive_zip, DONOR["zip_bytes"], True)
    require(archive_zip.stat().st_size == DONOR["zip_bytes"] and sha(archive_zip) == DONOR["zip_sha256"],
            "Donor ZIP bytes differ")
    archive = transport / "checkpoint.tar.gz"
    with zipfile.ZipFile(archive_zip) as zipped:
        infos = zipped.infolist()
        require(len(infos) == 2 and {i.filename for i in infos} == {"checkpoint.tar.gz", "checkpoint.sha256"},
                "Unexpected outer ZIP membership")
        require(all(not i.is_dir() and not (i.flag_bits & 1)
                    and stat.S_IFMT(i.external_attr >> 16) in (0, stat.S_IFREG) for i in infos),
                "Outer ZIP contains a nonregular or encrypted member")
        require(zipped.getinfo("checkpoint.sha256").file_size <= 256
                and zipped.getinfo("checkpoint.tar.gz").file_size == DONOR["tar_bytes"], "Wrong inner archive size")
        checksum = zipped.read("checkpoint.sha256")
        require(checksum.decode("ascii").split() == [DONOR["tar_sha256"], "checkpoint.tar.gz"],
                "Original inner checksum differs from external pin")
        (evidence / "donor-checkpoint.sha256").write_bytes(checksum)
        h, size = hashlib.sha256(), 0
        with zipped.open("checkpoint.tar.gz") as incoming, archive.open("xb") as outgoing:
            while block := incoming.read(1024 * 1024):
                size += len(block)
                require(size <= DONOR["tar_bytes"], "Oversize inner archive")
                h.update(block)
                outgoing.write(block)
        require(size == DONOR["tar_bytes"] and h.hexdigest() == DONOR["tar_sha256"], "Inner archive bytes differ")
    archive_zip.unlink()  # only this verified, reproducible transport copy
    with tarfile.open(archive, "r|gz") as tar:
        first = tar.next()
        require(first is not None and first.isfile() and first.name == "checkpoint.json"
                and first.size <= 64 * 1024**2, "Invalid donor marker")
        marker = json.load(tar.extractfile(first))
    require(marker.get("schema") == "jain-lean-checkpoint-v1"
            and marker.get("source_commit") == DONOR["compiled_source"], "Wrong donor compiled source")
    require(marker.get("producer") == {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(DONOR["run"]),
        "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_SHA": DONOR["compiled_source"], "GITHUB_WORKFLOW_SHA": DONOR["compiled_source"],
    }, "Donor checkpoint producer differs")
    identity = marker.get("identity", {})
    require(identity.get("platform") == "Linux" and identity.get("architecture") == "x86_64"
            and identity.get("compiler_sha256") == COMPILER
            and hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32] == ABI,
            "Donor compiler/configuration ABI differs")
    require(isinstance(marker.get("files_sha256"), dict)
            and len(marker["files_sha256"]) == DONOR["inventory_files"], "Donor inventory count differs")
    for name in (WORKFLOW, SCRIPT, CONFIG):
        target = evidence / "source" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / name, target)
    report = {
        "schema": "continuation-preglue-retry-preflight-69a1/v1",
        "status": "transport-authenticated-common-restore-required", "acceptance": "none",
        "compiled_source": head, "donor": DONOR, "primary_run": PRIMARY_RUN,
        "gh_version": version.decode("utf-8").strip(),
        "primary_activation": {
            "reason": "in-progress-primary-after-90-minutes",
            "actual_helper_created_at": helper["created_at"],
            "original_build_started_at": build_step["started_at"],
            "elapsed_provider_seconds": elapsed, "minimum_seconds": 90 * 60,
            "primary_rechecked_in_progress_before_zip_transfer": True,
        },
        "actual_producer": {k: os.environ[k] for k in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME",
            "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_REF")},
        "files_sha256": {p.relative_to(evidence).as_posix(): sha(p) for p in evidence.rglob("*") if p.is_file()},
        "checkpoint_members_extracted": False, "checkpoint_code_executed": False,
        "common_restore_and_fresh_checks_still_required": True,
    }
    write(evidence / "preflight.json", report)
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        stream.write("verified=true\n")
    print(json.dumps({"status": report["status"], "compiled_source": head, "donor_run": DONOR["run"]}))


def check_plan(repo):
    head = check_source(repo)
    plan = json.loads((repo / ".lean-ci/plan.json").read_text())
    roots = sorted(PREFIX + n for n in SHORT_HASHES)
    require(plan.get("schema") == "jain-lean-checkpoint-v1" and plan.get("source_commit") == head
            and plan.get("action") == ACTION and plan.get("roots") == roots
            and plan.get("audits") == [PREFIX + "Audit"] and plan.get("whole_project") is False
            and plan.get("source_sha256") == {PREFIX + n: h for n, h in SHORT_HASHES.items()},
            "The actual common plan is not the complete exact-source 17-root contribution")


def guard_before_build(repo):
    head = check_source(repo)
    state = repo / ".lean-ci"
    initial = json.loads((state / "retry-preflight/preflight.json").read_text())
    require(initial["compiled_source"] == head and initial["donor"] == DONOR,
            "Initial preflight is not the genuine helper/donor")
    guard = state / "retry-guard"
    require(not guard.exists(), "Post-restore guard output already exists")
    guard.mkdir()
    passed = False
    try:
        step = active_primary(guard, "primary-before-build")
        require(step.get("started_at") == initial["primary_activation"]["original_build_started_at"],
                "Original active build changed after restoration")
        passed = True
    finally:
        write(guard / "guard.json", {
            "schema": "continuation-preglue-parallel-guard-69a1/v1",
            "status": "primary-still-active" if passed else "guard-failed",
            "compiled_source": head, "primary_run": PRIMARY_RUN, "acceptance": "none",
            "initial_preflight_sha256": sha(state / "retry-preflight/preflight.json"),
            "files_sha256": {p.relative_to(guard).as_posix(): sha(p) for p in guard.rglob("*") if p.is_file()},
        })
    print("Original primary remains active after restoration; package/project work may proceed.")


def attach(repo):
    check_plan(repo)
    state = repo / ".lean-ci"
    latest = json.loads((state / "latest.json").read_text())
    run = Path(latest["run"])
    require(run.is_absolute() and run.parent == state / "runs" and re.fullmatch(r"[0-9]+", run.name)
            and run.is_dir() and not run.is_symlink(), "Invalid genuine current run directory")
    require(json.loads((run / "plan.json").read_text()) == json.loads((state / "plan.json").read_text()),
            "Latest run does not carry the genuine current plan")
    evidence = state / "retry-preflight"
    report = json.loads((evidence / "preflight.json").read_text())
    require(report["compiled_source"] == git(repo, "rev-parse", "HEAD") and report["donor"] == DONOR,
            "Preflight receipt source/donor differs")
    files = {p.relative_to(evidence).as_posix(): p for p in evidence.rglob("*") if p.is_file()}
    require(set(files) == set(report["files_sha256"]) | {"preflight.json"}
            and all(not p.is_symlink() for p in evidence.rglob("*"))
            and all(sha(files[n]) == h for n, h in report["files_sha256"].items()), "Preflight evidence changed")
    shutil.copytree(evidence, run / "retry-preflight")
    guard = state / "retry-guard"
    guard_report = json.loads((guard / "guard.json").read_text())
    require(guard_report["status"] == "primary-still-active"
            and guard_report["compiled_source"] == report["compiled_source"]
            and guard_report["initial_preflight_sha256"] == sha(evidence / "preflight.json"),
            "Post-restore guard is not bound to the original preflight")
    guard_files = {p.relative_to(guard).as_posix(): p for p in guard.rglob("*") if p.is_file()}
    require(set(guard_files) == set(guard_report["files_sha256"]) | {"guard.json"}
            and all(not p.is_symlink() for p in guard.rglob("*"))
            and all(sha(guard_files[n]) == h for n, h in guard_report["files_sha256"].items()),
            "Post-restore guard evidence changed")
    shutil.copytree(guard, run / "retry-guard")
    print("Attached original authenticated donor/source receipts to the genuine current run; no proof acceptance.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("preflight", "check-plan", "guard-before-build", "attach"))
    args = parser.parse_args()
    repo = Path.cwd().resolve()
    {"preflight": preflight, "check-plan": check_plan,
     "guard-before-build": guard_before_build, "attach": attach}[args.command](repo)


if __name__ == "__main__":
    main()
