#!/usr/bin/env python3
"""Bind and package the unchanged common Lean checks for physical phase slices.

This helper neither compiles Lean nor admits dependency artifacts. ci.py owns
cache validation, fresh root elaboration, warning policy, hashes and receipts.
A successful packet still requires independent contract and axiom review.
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

ACTION = "continuation-maps--breaking-phase-slice"
CONTRIBUTION = "ci/lean/contributions/continuation-physical-phase-20261209-0b33.json"
WORKFLOW = ".github/workflows/continuation-physical-phase-check-0b33.yml"
HELPER = "tools/lean/continuation_phase_evidence_0b33.py"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
LIMIT = 384 * 1024**2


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
            "Contribution must cover every changed Lean source and exact audit scope")
    ci.check_sources(repo, plan)
    return ci, plan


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
        "schema": "continuation-physical-phase-scoped-evidence-0b33/v1",
        "action": ACTION, "source_commit": head,
        "owned_roots": plan["roots"], "audit_roots": plan["audits"],
        "identity": summary["identity"], "build_status": summary["status"],
        "complete_fresh_receipts": complete,
        "producer": {name: os.environ.get(name) for name in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
            "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME")},
        "restored_cache_key": os.environ.get("RESTORED_ACTIONS_CACHE_KEY"),
        "dependency_cache": "Qualified by unchanged stock Lake and common ci.py; omitted from this packet",
        "files": inventory,
        "acceptance": "compiler-results-only-independent-original-contract-and-exhaustive-axiom-review-required",
    }
    destination = repo / ".phase-evidence-0b33"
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
    parser.add_argument("mode", choices=("scope", "pack"))
    args = parser.parse_args()
    repo = Path.cwd().resolve()
    if args.mode == "scope":
        _, plan = scope(repo)
        print(json.dumps({"action": ACTION, "roots": plan["roots"], "audits": plan["audits"]}))
    else:
        pack(repo)


if __name__ == "__main__":
    main()
