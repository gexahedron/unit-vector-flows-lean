#!/usr/bin/env python3
"""Package exact-source compiler evidence for disc preglue closeness.

This changes no build or acceptance gate. Borrowed dependency files remain
represented by ci.py's exact inherited/input inventories, never copied into
the evidence packet. Fresh owned outputs and their full logs are included.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
from pathlib import Path
import tarfile


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("jain_common_ci", HERE / "ci.py")
ci = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(ci)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--state", type=Path, default=Path(".lean-ci"))
    parser.add_argument("--contribution", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, state = args.repo.resolve(), args.state.resolve()
    contribution = args.contribution.resolve()
    latest = json.loads((state / "latest.json").read_text())
    run = Path(latest["run"]).resolve()
    if run.parent != state / "runs":
        raise ValueError("Build run is outside the task's state directory")
    plan = json.loads((run / "plan.json").read_text())
    specification = json.loads(contribution.read_text())
    prefix = "JainFirst.Unconditional.DiscCollarPreglueCloseness."
    if specification.get("action") != "collar-coverage--disc-slice-preglue-closeness":
        raise ValueError("Wrong original blueprint action")
    if specification.get("audits") != [prefix + "Audit4b50"]:
        raise ValueError("The complete origin audit must be included")
    if not specification.get("roots") or any(
            not isinstance(module, str) or not module.startswith(prefix)
            for module in specification["roots"]):
        raise ValueError("Implementation roots must remain in this contribution's namespace")
    if contribution != repo / "ci/lean/contributions/disc-preglue-closeness-4b50.json":
        raise ValueError("Unexpected contribution manifest")
    expected = sorted(set(specification["roots"] + specification["audits"]))
    if plan["roots"] != expected or plan["audits"] != specification["audits"]:
        raise ValueError("Build did not use this contribution's exact owned/audit roots")
    checked_base = os.environ.get("CHECKED_BASE_SHA")
    if os.environ.get("GITHUB_ACTIONS") == "true" and not checked_base:
        raise ValueError("Hosted evidence requires a verified integration base")
    if checked_base and (plan["base"] != checked_base or plan["comparison_base"] != checked_base):
        raise ValueError("Build plan does not use the verified integration base")
    ci.check_sources(repo, plan)
    source_commit = ci.output(["git", "rev-parse", "HEAD"], repo)
    if plan["source_commit"] != source_commit:
        raise ValueError("Plan and checked source commit differ")
    if os.environ.get("GITHUB_ACTIONS") == "true" and source_commit != os.environ.get("GITHUB_SHA"):
        raise ValueError("Hosted checkout differs from the event's checked integration commit")
    summary = json.loads((run / "summary.json").read_text())
    identity = ci.identity(repo)
    if summary["identity"] != identity:
        raise ValueError("Build/compiler identity changed before packaging")
    owned = [Path(*module.split(".")) for module in expected]
    files = {}
    for path in sorted(run.rglob("*")):
        if path.is_symlink():
            raise ValueError(f"Evidence cannot contain symlinks: {path}")
        if not path.is_file():
            continue
        relative = path.relative_to(run)
        if relative.parts[0] == "strict":
            suffix = path.relative_to(run / "strict")
            if not any(suffix.parent == stem.parent and suffix.name.startswith(stem.name + ".")
                       for stem in owned):
                continue
        elif relative.parts[0] != "logs" and not (len(relative.parts) == 1 and path.suffix == ".json"):
            raise ValueError(f"Unexpected build evidence file: {relative}")
        files["run/" + relative.as_posix()] = path
    for module in expected:
        path = ci.module_source(repo, module)
        files["source/" + path.relative_to(repo).as_posix()] = path
    for name in (*ci.CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py",
                 "tools/lean/disc_preglue_closeness_evidence_4b50.py",
                 ".github/workflows/disc-preglue-closeness-check-4b50.yml",
                 "tools/lean/verify_disc_preglue_closeness_4b50.py",
                 "docs/validation/disc-preglue-closeness-4b50/original-action.json",
                 "docs/validation/disc-preglue-closeness-4b50/original-contract-review.md"):
        path = repo / name
        files["source/" + name] = path
    files["source/" + contribution.relative_to(repo).as_posix()] = contribution
    # Bind every exported source/configuration/workflow byte to the actual
    # integration commit, rather than only to an earlier worktree snapshot.
    import hashlib
    import subprocess
    for name, path in files.items():
        if name.startswith("source/"):
            relative = name.removeprefix("source/")
            committed = subprocess.check_output(
                ["git", "show", source_commit + ":" + relative], cwd=repo)
            if hashlib.sha256(committed).hexdigest() != ci.digest(path):
                raise ValueError("Exported source differs from the checked commit: " + relative)
    for name in ("disc-preglue-4b50-donor.json",
                 "disc-preglue-4b50-incremental-cache.json"):
        receipt = state / name
        if receipt.exists():
            files["provenance/" + name] = receipt
    uncompressed = sum(path.stat().st_size for path in files.values())
    if uncompressed > 384 * 1024**2:
        raise ValueError("Scoped evidence exceeds its 384 MiB uncompressed budget")
    args.output.mkdir(parents=True, exist_ok=True)
    inventory = {name: {"sha256": ci.digest(path), "bytes": path.stat().st_size}
                 for name, path in files.items()}
    manifest = {
        "schema": "disc-preglue-closeness-scoped-check-evidence-4b50/v1",
        "identity": identity, "source_commit": source_commit,
        "producer": {key: os.environ.get(key) for key in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
            "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME", "GITHUB_SHA", "PR_HEAD_SHA", "BASE_SHA",
            "CHECKED_BASE_SHA", "PR_NUMBER", "PR_HEAD_REF")},
        "action": specification["action"], "owned_roots": expected,
        "audit_roots": specification["audits"], "build_status": summary["status"],
        "strict_results_present": (run / "strict-results.json").is_file(),
        "borrowed_inventory_present": (run / "strict-inherited.json").is_file(),
        "borrowed_dependency_files_included": False,
        "files": inventory, "uncompressed_bytes": uncompressed,
        "acceptance": "compiler-evidence-only-independent-axiom-and-original-contract-review-required",
    }
    manifest_path = args.output / "manifest.json"
    ci.write_json(manifest_path, manifest)
    archive = args.output / "evidence.tar.gz"
    if archive.exists():
        raise ValueError("Refusing to overwrite an existing evidence archive")
    with tarfile.open(archive, "w:gz", compresslevel=6) as tar:
        tar.add(manifest_path, arcname="manifest.json", recursive=False)
        for name, path in files.items():
            tar.add(path, arcname=name, recursive=False)
            if ci.digest(path) != inventory[name]["sha256"]:
                raise ValueError(f"Evidence changed while packaging: {name}")
    if archive.stat().st_size > 128 * 1024**2:
        raise ValueError("Scoped evidence exceeds its 128 MiB transfer budget")
    (args.output / "evidence.sha256").write_text(f"{ci.digest(archive)}  evidence.tar.gz\n")
    print(json.dumps({"archive": str(archive), "bytes": archive.stat().st_size,
                      "sha256": ci.digest(archive), "build_status": summary["status"],
                      "files": len(files)}))


if __name__ == "__main__":
    main()
