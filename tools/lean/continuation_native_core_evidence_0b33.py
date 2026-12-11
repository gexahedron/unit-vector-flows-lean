#!/usr/bin/env python3
"""Bind and package the unchanged common Lean native-core diagnostics.

This helper neither compiles Lean nor admits dependency artifacts. ci.py owns
cache validation, fresh root elaboration, warning policy, hashes and receipts.
A successful diagnostic packet leaves full contribution and action acceptance open.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tarfile
import shutil
import tempfile

ACTION = "continuation-maps--breaking-phase-slice"
CONTRIBUTION = "ci/lean/diagnostics/continuation-physical-phase-native-core-0b33.json"
FULL_CONTRIBUTION = "ci/lean/contributions/continuation-physical-phase-20261209-0b33.json"
AUDIT_MODULE = "JainFirst.Unconditional.ContinuationPhysicalPhase.NativeCoreAudit"
OWNERS = (
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.Ray",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.Readout",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment",
    "JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes",
)
WORKFLOW = ".github/workflows/continuation-native-core-check-0b33.yml"
HELPER = "tools/lean/continuation_native_core_evidence_0b33.py"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
LIMIT = 192 * 1024**2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_text())


def scope(repo):
    spec = importlib.util.spec_from_file_location("phase_common_ci", repo / "tools/lean/ci.py")
    ci = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ci)
    contribution = read(repo / CONTRIBUTION)
    plan = read(repo / ".lean-ci/plan.json")
    expected = sorted(set(contribution["roots"] + contribution["audits"]))
    require(contribution["action"] == ACTION and contribution["audits"],
            "Expected one original phase action and explicit audit roots")
    require(plan["action"] == ACTION and plan["roots"] == expected
            and plan["audits"] == contribution["audits"],
            "Diagnostic plan must cover exactly its implementation owners and exhaustive audit")
    require(contribution["roots"] == list(OWNERS)
            and contribution["audits"] == [AUDIT_MODULE]
            and contribution.get("diagnostic_scope") == "native-core-only-full-action-remains-open"
            and contribution.get("full_action_acceptance") is False
            and contribution.get("full_contribution_manifest") == FULL_CONTRIBUTION,
            "Native-core manifest must retain the exact twelve owners and diagnostic-only scope")
    require(plan["base"] is None and plan["comparison_base"] is None
            and plan["changed_paths"] == [] and plan["whole_project"] is False,
            "This explicit native-core diagnostic must not masquerade as the complete contribution")
    ci.check_sources(repo, plan)
    return ci, plan


def bootstrap(repo):
    """Restore one pinned successful main checkpoint through unchanged ci.restore."""
    ci, _ = scope(repo)
    require(not os.environ.get("RESTORED_ACTIONS_CACHE_KEY"),
            "Portable bootstrap is only for an actual Actions cache miss")
    state = repo / ".lean-ci"
    provenance = state / "phase-main-cache-provenance"
    provenance.mkdir(exist_ok=False)
    repository = "gexahedron/unit-vector-flows-lean"
    source = "8dff0128950400292d98f16e584be93e058ac31e"
    run_id = 48169698680
    archive_sha = "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
    run = json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{repository}/actions/runs/{run_id}"], cwd=repo, text=True))
    ci.write_json(provenance / "run.json", run)
    require(run["id"] == run_id and run["head_sha"] == source
            and run["head_branch"] == "main" and run["event"] == "push"
            and run["path"] == ".github/workflows/lean-ci.yml"
            and run["conclusion"] == "success" and run["run_attempt"] == 1
            and run["head_repository"]["full_name"] == repository,
            "Portable cache producer is not the pinned successful main run")
    listing = json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{repository}/actions/runs/{run_id}/artifacts"],
        cwd=repo, text=True))
    ci.write_json(provenance / "artifacts.json", listing)
    matches = [a for a in listing["artifacts"] if a["name"] == "lean-checkpoint-1"]
    require(len(matches) == 1, "Pinned checkpoint artifact is absent or ambiguous")
    artifact = matches[0]
    require(artifact["id"] == 16223281123
            and artifact["size_in_bytes"] == 3599096777
            and artifact["digest"] == "sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
            and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == run_id
            and artifact["workflow_run"]["head_sha"] == source,
            "Pinned checkpoint artifact metadata differs")
    # Account for the compressed archive before transferring it. The exact
    # unpacked inventory is measured below, before the common restore mutates.
    require(shutil.disk_usage(state).free > artifact["size_in_bytes"] + 6 * 1024**3,
            "Insufficient disk for the pinned archive and initial headroom")
    with tempfile.TemporaryDirectory(dir=state) as directory:
        command = ["gh", "run", "download", str(run_id), "--repo", repository,
                   "--name", "lean-checkpoint-1", "--dir", directory]
        ci.write_json(provenance / "download-command.json", command)
        with (provenance / "download.log").open("w") as stream:
            subprocess.run(command, cwd=repo, check=True, stdout=stream, stderr=subprocess.STDOUT)
        archive = Path(directory) / "checkpoint.tar.gz"
        require(archive.stat().st_size == 3599096419 and digest(archive) == archive_sha,
                "Pinned portable checkpoint body differs")
        require((Path(directory) / "checkpoint.sha256").read_text().split()[0] == archive_sha,
                "Original portable checksum sidecar differs")
        count, unpacked = 0, 0
        with tarfile.open(archive, "r|gz") as tar:
            for member in tar:
                count += 1
                unpacked += member.size
                require(unpacked <= 64 * 1024**3, "Checkpoint exceeds the common archive limit")
                if member.name == "checkpoint.json":
                    require(member.isfile() and member.size < 64 * 1024**2,
                            "Invalid original checkpoint marker")
                    marker = json.load(tar.extractfile(member))
                    ci.write_json(provenance / "checkpoint.json", marker)
        require(count == 101477, "Pinned checkpoint inventory count differs")
        resource_plan = {"archive_bytes": archive.stat().st_size,
                         "unpacked_bytes": unpacked, "member_count": count,
                         "free_bytes": shutil.disk_usage(state).free,
                         "future_headroom_bytes": 6 * 1024**3}
        ci.write_json(provenance / "resource-plan.json", resource_plan)
        require(resource_plan["free_bytes"] >= unpacked + resource_plan["future_headroom_bytes"],
                "Insufficient disk for verified staging and subsequent proof work")
        # No source, recipe, receipt or common guard is changed. The original
        # complete inventory and ABI checks run before its cache is installed.
        ci.restore(repo, state, archive, archive_sha)
    ci.write_json(provenance / "restored.json", {
        "producer_run": run_id, "producer_source": source, "artifact_id": artifact["id"],
        "archive_sha256": archive_sha, "identity": ci.identity(repo),
        "actual_actions_cache_key": os.environ.get("RESTORED_ACTIONS_CACHE_KEY"),
        "acceptance": "compatible-dependency-progress-only-owned-fresh-checks-still-required"})
    print("Pinned main checkpoint restored; owned fresh checks remain required", flush=True)


def pack(repo):
    ci, plan = scope(repo)
    state = repo / ".lean-ci"
    latest = read(state / "latest.json")
    run = Path(latest["run"]).resolve()
    require(run.parent == state / "runs", "Run is outside the contribution state")
    summary = read(run / "summary.json")
    require(summary["plan"] == plan and summary["identity"] == ci.identity(repo),
            "Plan, compiler or configuration differs from the original build")
    result_path = run / "strict-results.json"
    results = read(result_path) if result_path.exists() else {"records": [], "audits": []}
    records = results["records"]
    passed = {r["module"] for r in records
              if r.get("status") == "passed" and r.get("inputs_stable") is True
              and r.get("exit_code") == 0}
    complete = (passed == set(plan["roots"])
                and len(records) == len(plan["roots"])
                and results["audits"] == plan["audits"])
    if summary["status"] == "strict-roots-passed-review-required":
        require(complete, "Successful summary lacks a complete stable fresh-root receipt set")
    allowed = {m.replace(".", "/") + suffix for m in plan["roots"] for suffix in SUFFIXES}
    files = {}
    for path in sorted(run.rglob("*")):
        require(not path.is_symlink(), "Run evidence must not contain links")
        if not path.is_file():
            continue
        relative = path.relative_to(run)
        if relative.parts[0] == "strict" and "/".join(relative.parts[1:]) not in allowed:
            continue
        files["run/" + relative.as_posix()] = path
    provenance = state / "phase-main-cache-provenance"
    if provenance.exists():
        for path in sorted(provenance.rglob("*")):
            require(not path.is_symlink(), "Cache provenance must not contain links")
            if path.is_file():
                files["cache-provenance/" + path.relative_to(provenance).as_posix()] = path
    for module in plan["roots"]:
        path = ci.module_source(repo, module)
        files["source/" + path.relative_to(repo).as_posix()] = path
    for name in (*ci.CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py",
                 HELPER, WORKFLOW, CONTRIBUTION):
        files["source/" + name] = repo / name
    require(all(p.is_file() and not p.is_symlink() for p in files.values()),
            "Evidence source is absent or linked")
    require(sum(p.stat().st_size for p in files.values()) < LIMIT,
            "Owned evidence exceeds the bounded transfer size")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    require(head == os.environ.get("GITHUB_SHA"), "Evidence checkout differs from event source")
    inventory = {name: {"sha256": digest(path), "bytes": path.stat().st_size}
                 for name, path in files.items()}
    manifest = {
        "schema": "continuation-physical-phase-native-core-diagnostics-0b33/v1",
        "action": ACTION, "source_commit": head,
        "diagnostic_only": True, "full_action_acceptance": False,
        "full_contribution_manifest": FULL_CONTRIBUTION,
        "audit_derivation": read(repo / CONTRIBUTION)["audit_derivation"],
        "owned_roots": plan["roots"], "audit_roots": plan["audits"],
        "identity": summary["identity"], "build_status": summary["status"],
        "complete_fresh_receipts": complete,
        "producer": {name: os.environ.get(name) for name in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
            "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME")},
        "restored_cache_key": os.environ.get("RESTORED_ACTIONS_CACHE_KEY"),
        "dependency_cache": "Qualified by unchanged stock Lake and common ci.py; omitted from this packet",
        "files": inventory,
        "acceptance": "native-core-diagnostics-only-full-contribution-and-independent-original-contract-review-still-required",
    }
    destination = repo / ".phase-native-core-evidence-0b33"
    destination.mkdir(exist_ok=False)
    ci.write_json(destination / "manifest.json", manifest)
    archive = destination / "evidence.tar.gz"
    with tarfile.open(archive, "w:gz") as tar:
        tar.add(destination / "manifest.json", arcname="manifest.json", recursive=False)
        for name, path in files.items():
            tar.add(path, arcname=name, recursive=False)
            require(digest(path) == inventory[name]["sha256"], "Evidence changed during packing")
    require(archive.stat().st_size < LIMIT, "Compressed evidence exceeds the transfer limit")
    (destination / "evidence.sha256").write_text(digest(archive) + "  evidence.tar.gz\n")
    print(json.dumps({"source_commit": head, "build_status": summary["status"],
                      "complete_fresh_receipts": complete, "bytes": archive.stat().st_size,
                      "sha256": digest(archive)}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("scope", "bootstrap", "pack"))
    args = parser.parse_args()
    repo = Path.cwd().resolve()
    if args.mode == "scope":
        _, plan = scope(repo)
        print(json.dumps({"action": ACTION, "roots": plan["roots"], "audits": plan["audits"]}))
    elif args.mode == "bootstrap":
        bootstrap(repo)
    else:
        pack(repo)


if __name__ == "__main__":
    main()
