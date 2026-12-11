#!/usr/bin/env python3
"""Pinned cache transport and bounded evidence for PR 216.

This helper never changes the common Lean controllers. Failed donor progress is
only a cache seed; the nine owned roots still require the unchanged fresh gate.
"""
import base64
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
import tempfile
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-phase-normalization-20261210-5e363"
WORKFLOW = ".github/workflows/continuation-phase-validate-5e363.yml"
MANIFEST = "ci/lean/contributions/continuation-phase-normalization-20261210-5e363.json"
ACTION = "continuation-maps--breaking-phase-normalization"
PREFIX = "JainFirst.Unconditional.ContinuationPhaseNormalization."
MODULES = {PREFIX + x for x in ("Core", "SequenceRoots", "PhaseReturn", "Domain",
    "ReferenceDerivative", "ReferenceIntegral", "Native", "Audit", "AuditScan")}
AUDITS = {PREFIX + "Audit", PREFIX + "AuditScan"}
GIT_BLOBS = {
    "tools/lean/ci.py": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
    "tools/lean/lean_gate.py": "6ca3bf0ddf9629f721a4c1c494534d33da641d4b",
    MANIFEST: "f0e065e734165eb984d17648610b1d2226743334",
}
DONOR_RUN = 48465693178
DONOR_ARTIFACT = 16364115607
DONOR_HEAD = "8d9a6d47b5401eefe9695b69b33f4f15268f6c2b"
DONOR_SOURCE = "53ce857c729f12e2e349065034b47130d76cd1e5"
ZIP_SHA = "bb773381d47eae2a995b8be901ff215e2e5272cc3ce4de95a8420b9eac79bf8d"
ZIP_BYTES = 2793855239
TAR_SHA = "ccb49cba9c88a1313be281ef92136bac1be8625f56df653fe1f1c77444a0673b"
TAR_BYTES = 2793854881
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SCHEMA = "jain-lean-checkpoint-v1"
SEED = Path(".lean-ci/continuation-phase-seed-5e363")
PACKET = Path("continuation-phase-evidence-5e363")
MAX_STREAM_ZIP = 32 * 1024**2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def api(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))


def git_head():
    return subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()


def guard():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_EVENT_NAME") == "pull_request",
            "Wrong repository or event")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    pr = event["pull_request"]
    require(event["number"] == 216 and pr["number"] == 216
            and pr["head"]["repo"]["full_name"] == REPO
            and pr["base"]["repo"]["full_name"] == REPO
            and pr["head"]["ref"] == BRANCH
            and git_head() == os.environ["GITHUB_SHA"], "Wrong PR/source context")
    for path, expected in GIT_BLOBS.items():
        data = Path(path).read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(actual == expected, "Pinned controller/manifest changed: " + path)
    return event


def bootstrap():
    guard()
    require(not Path(".lean-ci/cache").exists(), "Expected an empty private cache destination")
    require(subprocess.check_output([sys.executable, "tools/lean/ci.py", "key"],
                                   text=True).strip() == ABI, "Current compiler ABI mismatch")
    SEED.mkdir(parents=True, exist_ok=False)
    run = api(f"repos/{REPO}/actions/runs/{DONOR_RUN}/attempts/1")
    require(run["id"] == DONOR_RUN and run["run_attempt"] == 1
            and run["head_sha"] == DONOR_HEAD and run["head_branch"] == BRANCH
            and run["head_repository"]["full_name"] == REPO
            and run["event"] == "pull_request"
            and run["path"] == ".github/workflows/lean-ci.yml"
            and run["status"] == "completed" and run["conclusion"] == "failure",
            "Unexpected donor producer")
    artifact = api(f"repos/{REPO}/actions/artifacts/{DONOR_ARTIFACT}")
    require(not artifact["expired"] and artifact["name"] == "lean-checkpoint-1"
            and artifact["workflow_run"]["id"] == DONOR_RUN
            and artifact["workflow_run"]["head_sha"] == DONOR_HEAD
            and artifact["size_in_bytes"] == ZIP_BYTES
            and artifact["digest"] == "sha256:" + ZIP_SHA, "Unexpected donor artifact")
    (SEED / "donor-run.json").write_bytes(encoded(run))
    (SEED / "donor-artifact.json").write_bytes(encoded(artifact))
    with tempfile.TemporaryDirectory(prefix="phase-seed-5e363-", dir=os.environ["RUNNER_TEMP"]) as folder:
        work = Path(folder)
        outer, inner = work / "checkpoint.zip", work / "checkpoint.tar.gz"
        with outer.open("xb") as output:
            subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{DONOR_ARTIFACT}/zip"],
                           stdout=output, check=True, timeout=600)
        require(outer.stat().st_size == ZIP_BYTES and digest(outer) == ZIP_SHA,
                "Donor ZIP size/checksum mismatch")
        with zipfile.ZipFile(outer) as archive:
            require(sorted(archive.namelist()) == ["checkpoint.sha256", "checkpoint.tar.gz"],
                    "Unexpected donor ZIP inventory")
            require(archive.getinfo("checkpoint.sha256").file_size <= 1024
                    and archive.getinfo("checkpoint.tar.gz").file_size == TAR_BYTES,
                    "Unexpected donor ZIP member size")
            checksum = archive.read("checkpoint.sha256")
            fields = checksum.decode().split()
            require(len(fields) == 2 and fields[0] == TAR_SHA
                    and fields[1] in ("checkpoint.tar.gz", "*checkpoint.tar.gz"),
                    "Unexpected donor TAR checksum declaration")
            with archive.open("checkpoint.tar.gz") as source, inner.open("xb") as target:
                shutil.copyfileobj(source, target)
        require(inner.stat().st_size == TAR_BYTES and digest(inner) == TAR_SHA,
                "Donor TAR size/checksum mismatch")
        outer.unlink()
        (SEED / "donor-checkpoint.sha256").write_bytes(checksum)
        with tarfile.open(inner, "r:gz") as archive:
            first = archive.next()
            require(first is not None and first.name == "checkpoint.json"
                    and first.isfile() and first.size <= 64 * 1024**2,
                    "Unexpected donor checkpoint manifest")
            raw = archive.extractfile(first).read()
            require(len(raw) == first.size, "Truncated donor checkpoint manifest")
            marker = json.loads(raw)
        (SEED / "donor-checkpoint.json").write_bytes(raw)
        require(marker["schema"] == SCHEMA and marker["source_commit"] == DONOR_SOURCE
                and marker["identity"]["compiler_sha256"] == COMPILER
                and hashlib.sha256(json.dumps(marker["identity"], sort_keys=True).encode()).hexdigest()[:32] == ABI
                and len(marker["files_sha256"]) == 83024
                and marker["producer"] == {
                    "GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ID": str(DONOR_RUN),
                    "GITHUB_RUN_ATTEMPT": "1", "GITHUB_WORKFLOW_SHA": DONOR_SOURCE,
                    "GITHUB_EVENT_NAME": "pull_request", "GITHUB_SHA": DONOR_SOURCE,
                }, "Donor checkpoint provenance mismatch")
        command = [sys.executable, "tools/lean/ci.py", "restore", str(inner), "--sha256", TAR_SHA]
        result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (SEED / "restore.log").write_bytes(result.stdout)
        print(result.stdout.decode(errors="replace"), end="")
        require(result.returncode == 0, "Unchanged ci.py.restore rejected the donor")
    receipt = {"schema": "continuation-phase-pinned-seed-v1", "donor_run": DONOR_RUN,
               "donor_attempt": 1, "donor_artifact": DONOR_ARTIFACT,
               "donor_head": DONOR_HEAD, "donor_executed_source": DONOR_SOURCE,
               "zip_sha256": ZIP_SHA, "tar_sha256": TAR_SHA, "abi_key": ABI,
               "current_source": git_head(), "controller_git_blobs": GIT_BLOBS,
               "seed_files": {p.name: digest(p) for p in sorted(SEED.iterdir()) if p.is_file()},
               "acceptance": "dependency-progress-only",
               "limitation": "Failed donor progress is not proof acceptance; current roots require fresh checks."}
    (SEED / "receipt.json").write_bytes(encoded(receipt))
    print(json.dumps({"restored_donor": DONOR_RUN, "acceptance": "dependency-progress-only"}))


def scope():
    guard()
    plan = json.loads(Path(".lean-ci/plan.json").read_bytes())
    require(plan["schema"] == SCHEMA and plan["action"] == ACTION
            and plan["source_commit"] == git_head() and not plan["whole_project"]
            and len(plan["roots"]) == 9 and set(plan["roots"]) == MODULES
            and set(plan["audits"]) == AUDITS
            and set(plan["source_sha256"]) == MODULES, "Unexpected nine-root plan")
    for module, expected in plan["source_sha256"].items():
        require(digest(Path(module.replace(".", "/") + ".lean")) == expected,
                "Planned source changed: " + module)
    return plan


def pack():
    event = guard()
    plan = scope()
    spec = importlib.util.spec_from_file_location("phase_extract",
                                                  "tools/lean/continuation_phase_extract_5e363.py")
    extract = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(extract)
    pin = {"run_id": int(os.environ["GITHUB_RUN_ID"]),
           "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
           "head_sha": event["pull_request"]["head"]["sha"], "executed_sha": git_head(),
           "producer_workflow": WORKFLOW, "source_sha256": plan["source_sha256"]}
    run = api(f"repos/{REPO}/actions/runs/{pin['run_id']}")
    require(run["head_sha"] == pin["head_sha"] and run["event"] == "pull_request"
            and run["path"] == WORKFLOW and run["run_attempt"] == pin["run_attempt"]
            and run["head_branch"] == BRANCH and run["head_repository"]["full_name"] == REPO,
            "Unexpected current producer")
    archive = Path(".lean-ci/checkpoint.tar.gz")
    checksum = Path(".lean-ci/checkpoint.sha256").read_bytes()
    fields = checksum.decode().split()
    require(len(fields) == 2 and re.fullmatch(r"[0-9a-f]{64}", fields[0])
            and fields[1] in ("checkpoint.tar.gz", "*checkpoint.tar.gz")
            and digest(archive) == fields[0], "Current checkpoint checksum mismatch")
    extract.DESTINATION = PACKET
    packet = extract.Export()
    packet.save("extraction-pin.json", encoded(pin))
    packet.save("producer-run-at-pack.json", encoded(run))
    packet.save("checkpoint.sha256", checksum)
    for path in sorted(SEED.iterdir()):
        require(path.is_file() and not path.is_symlink(), "Invalid seed evidence")
        packet.save("seed/" + path.name, path.read_bytes())
    with archive.open("rb") as stream:
        marker, prefix, selected, report = extract.inspect_tar(stream, pin, packet)
    report.update(extract.validate_run(marker, prefix, selected, pin, packet))
    report.update(schema="continuation-phase-inline-evidence-v1",
                  producer_run=pin["run_id"], producer_attempt=pin["run_attempt"],
                  producer_workflow=WORKFLOW, executed_source_commit=git_head(),
                  checkpoint_tar_sha256=fields[0], inspector_checkout=git_head(),
                  acceptance="exact-compiler-evidence-only-independent-review-required",
                  limitation="Producer was still running when packed; final GitHub conclusion and artifact digest require independent confirmation.",
                  exported_files=dict(packet.files), export_bytes_before_report=packet.total)
    packet.save("extraction.json", encoded(report))
    print(json.dumps({"strict_packet_files": len(packet.files), "strict_packet_bytes": packet.total,
                      "all_strict_records_passed": report["all_strict_records_passed"],
                      "acceptance": report["acceptance"]}, indent=2))


if __name__ == "__main__":
    require(len(sys.argv) == 2 and sys.argv[1] in ("bootstrap", "scope", "pack"), "Expected bootstrap, scope, or pack")
    {"bootstrap": bootstrap, "scope": scope, "pack": pack}[sys.argv[1]]()
