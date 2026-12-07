#!/usr/bin/env python3
"""Preserve exact raw review inputs and successful bounded compiler progress.

The resulting artifact is a branch-specific evidence/progress packet. It is
not a common Lake cache archive; it contains no invented Lake metadata.
"""
import json
import os
from pathlib import Path
import shutil
import tarfile
import time
from ci_common import BASE, REPO, BUILD, SCRIPTS, EVIDENCE, SPEC, PARTS, sha, require, write_json


def copy(source, destination):
    source, destination = Path(source), Path(destination)
    require(source.is_file() and not source.is_symlink(), "Evidence input is not a regular file")
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists():
        require(sha(destination) == sha(source), "Evidence destination has different bytes")
    else:
        shutil.copyfile(source, destination)


def main():
    require(os.environ.get("GITHUB_ACTIONS") == "true" and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted",
            "Evidence export belongs to the isolated hosted job")
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    for name in [*json.loads((SCRIPTS / "control-files.json").read_text())["files"], "control-files.json"]:
        copy(SCRIPTS / name, EVIDENCE / "controls" / name)
    for name in ("ci-prepare.json", "disk-preflight.json", "current-closure.json", "exact-import-closure.json",
                 "exact-import-parser.log", "fresh-run.json"):
        if (BUILD / name).is_file():
            copy(BUILD / name, EVIDENCE / name)
    for directory, target in ((BUILD / "ci-bootstrap", EVIDENCE / "ci-bootstrap"),
                              (BUILD / "dependency-fresh/receipts", EVIDENCE / "dependency-receipts"),
                              (BUILD / "dependency-fresh/logs", EVIDENCE / "dependency-logs")):
        if directory.is_dir():
            for path in sorted(directory.rglob("*")):
                if path.is_file():
                    copy(path, target / path.relative_to(directory))
    if (BUILD / "dependency-fresh/active.json").is_file():
        copy(BUILD / "dependency-fresh/active.json", EVIDENCE / "dependency-active.json")
    for module in SPEC["dependencies"]:
        for directory, extension, target in (("receipts", ".json", "original-receipts"), ("logs", ".log", "original-logs")):
            path = BUILD / directory / (module + extension)
            if path.is_file():
                copy(path, EVIDENCE / target / path.name)
    history = BUILD / "receipts/history"
    if history.is_dir():
        for path in history.iterdir():
            if path.is_file():
                copy(path, EVIDENCE / "original-receipts/history" / path.name)
    for path in SPEC["proof_files"]:
        if (REPO / path).is_file():
            copy(REPO / path, EVIDENCE / "sources" / path)
    # Preserve bounded dependency progress even when a later dependency or owned
    # theorem fails. Every part is still tied to its source/receipt/log; consumers
    # must independently qualify the packet before any later adoption.
    for module in SPEC["source_replay"]["allowed_frontier"]:
        receipt = BUILD / "dependency-fresh/receipts" / (module + ".json")
        if not receipt.is_file():
            continue
        stem = REPO / ".lake/build/lib/lean" / Path(*module.split("."))
        for suffix in PARTS:
            path = Path(str(stem) + suffix)
            if path.is_file():
                copy(path, EVIDENCE / "dependency-outputs" / (module.replace(".", "/") + suffix))
    locator = BUILD / "fresh-run.json"
    if locator.is_file():
        location = json.loads(locator.read_text())
        run = Path(location["run"])
        for name in ("summary.json", "strict-results.json", "strict-inherited.json", "plan.json"):
            if (run / name).is_file():
                copy(run / name, EVIDENCE / ("run-" + name))
        if (Path(location["plan"])).is_file():
            copy(Path(location["plan"]), EVIDENCE / "plan.json")
        if (run / "logs").is_dir():
            for path in sorted((run / "logs").iterdir()):
                if path.is_file():
                    copy(path, EVIDENCE / "logs" / path.name)
        for module in SPEC["targets"]:
            stem = run / "strict" / Path(*module.split("."))
            if stem.parent.is_dir():
                for path in stem.parent.glob(stem.name + ".*"):
                    if path.is_file():
                        copy(path, EVIDENCE / "outputs" / path.relative_to(run / "strict"))
    write_json(EVIDENCE / "producer.json", {"source_commit": SPEC["source_commit"],
               "producer": {k: os.environ.get(k) for k in ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                                                           "GITHUB_SHA", "GITHUB_WORKFLOW_REF", "GITHUB_WORKFLOW_SHA")},
               "exported_unix_time": time.time(), "executed_driver": SPEC["control_driver"],
               "prerequisite_kind": "branch-specific-raw-namespace-qualification",
               "acceptance": "compiler evidence and partial progress only; independent original-contract and exhaustive-audit review required"})
    files = {str(path.relative_to(EVIDENCE)): {"sha256": sha(path), "bytes": path.stat().st_size}
             for path in sorted(EVIDENCE.rglob("*")) if path.is_file() and path != EVIDENCE / "inventory.json"}
    write_json(EVIDENCE / "inventory.json", {"source_commit": SPEC["source_commit"], "files": files})
    print(json.dumps({"files": len(files), "bytes": sum(v["bytes"] for v in files.values()),
                      "evidence": str(EVIDENCE), "status": "exported-review-required"}), flush=True)


if __name__ == "__main__":
    main()
