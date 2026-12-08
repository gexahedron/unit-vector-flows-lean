#!/usr/bin/env python3
"""Package the complete small proof-check evidence for PR 123.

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

MODULE_PREFIX = "JainFirst.Unconditional.ContinuationCollaredMaslov."
IMPLEMENTATION_ROOTS = tuple(MODULE_PREFIX + name for name in (
    "NativeSections", "ClosedDifference", "GeometricMaslov", "CappedMaslov",
    "SelectedApplication", "SelectedRelativeApplication", "Consumer",
))
AUDIT_ROOT = MODULE_PREFIX + "Audit"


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
    expected = sorted((*IMPLEMENTATION_ROOTS, AUDIT_ROOT))
    if (specification["action"] != "cylindrical-continuation-energy--collared-maslov"
            or sorted(specification["roots"]) != sorted(IMPLEMENTATION_ROOTS)
            or specification["audits"] != [AUDIT_ROOT]):
        raise ValueError("The scoped evidence contract requires the reviewed seven implementation roots and audit")
    if plan["roots"] != expected or plan["audits"] != specification["audits"]:
        raise ValueError("Build did not use this contribution's exact owned/audit roots")
    checked_base = os.environ.get("CHECKED_BASE_SHA")
    if os.environ.get("GITHUB_ACTIONS") == "true" and not checked_base:
        raise ValueError("Hosted evidence requires a verified integration base")
    if checked_base and (plan["base"] != checked_base or plan["comparison_base"] != checked_base):
        raise ValueError("Build plan does not use the verified integration base")
    ci.check_sources(repo, plan)
    summary = json.loads((run / "summary.json").read_text())
    source_commit = ci.output(["git", "rev-parse", "HEAD"], repo)
    if plan["source_commit"] != source_commit or summary["plan"] != plan:
        raise ValueError("Checked source/plan changed before evidence packaging")
    identity = ci.identity(repo)
    if summary["identity"] != identity:
        raise ValueError("Build/compiler identity changed before packaging")
    if summary["status"] == "strict-roots-passed-review-required":
        inherited = json.loads((run / "strict-inherited.json").read_text())
        if inherited["inputs_stable"] is not True or inherited["owned_roots"] != expected:
            raise ValueError("Passing evidence lacks stable inherited inputs for the exact owned roots")
        receipts = json.loads((run / "strict-results.json").read_text())["records"]
        if len(receipts) != 8 or {row["module"] for row in receipts} != set(expected):
            raise ValueError("Passing evidence omitted or duplicated an owned strict receipt")
        companions = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
        for row in receipts:
            if row["status"] != "passed" or row["exit_code"] != 0 or row["inputs_stable"] is not True:
                raise ValueError("Passing evidence contains a failed or unstable strict receipt")
            source = ci.module_source(repo, row["module"])
            if row["source_sha256"] != ci.digest(source):
                raise ValueError("A passing receipt does not match the packaged owned source")
            if row["compiler_sha256"] != identity["compiler_sha256"]:
                raise ValueError("A passing receipt does not match the checked compiler")
            log = run / "logs" / (row["module"] + ".log")
            if row["log_sha256"] != ci.digest(log):
                raise ValueError("A passing receipt does not match the packaged compiler log")
            stem = "strict/" + row["module"].replace(".", "/")
            if set(row["outputs_sha256"]) != {stem + suffix for suffix in companions}:
                raise ValueError("Passing evidence lacks all six exact owned output companions")
            for name, digest in row["outputs_sha256"].items():
                if ci.digest(run / name) != digest:
                    raise ValueError("A fresh owned output changed before packaging")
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
                 "tools/lean/collared_maslov_evidence_7ecd.py",
                 ".github/workflows/collared-maslov-check-7ecd.yml"):
        path = repo / name
        files["source/" + name] = path
    files["source/" + contribution.relative_to(repo).as_posix()] = contribution
    uncompressed = sum(path.stat().st_size for path in files.values())
    if uncompressed > 384 * 1024**2:
        raise ValueError("Scoped evidence exceeds its 384 MiB uncompressed budget")
    args.output.mkdir(parents=True, exist_ok=True)
    inventory = {name: {"sha256": ci.digest(path), "bytes": path.stat().st_size}
                 for name, path in files.items()}
    manifest = {
        "schema": "collared-maslov-scoped-check-evidence-7ecd/v1",
        "identity": identity, "source_commit": source_commit,
        "producer": {key: os.environ.get(key) for key in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
            "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME", "GITHUB_SHA", "PR_HEAD_SHA", "BASE_SHA",
            "CHECKED_BASE_SHA")},
        "action": specification["action"], "owned_roots": expected,
        "audit_roots": specification["audits"], "build_status": summary["status"],
        "strict_results_present": (run / "strict-results.json").is_file(),
        "borrowed_inventory_present": (run / "strict-inherited.json").is_file(),
        "borrowed_dependency_files_included": False,
        "cache_provenance": {
            "abi_key": ci.abi_key(identity),
            "restored_actions_cache_key": os.environ.get("RESTORED_CACHE_KEY"),
            "planned_actions_cache_key": os.environ.get("PLANNED_CACHE_KEY"),
            "restore_policy": "Compatible standard content-addressed Lake cache; all owned roots are freshly checked.",
            "portable_checkpoint_included": False,
            "scope": "Dependency cache progress is separate from owned compiler evidence and mathematical acceptance.",
        },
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

