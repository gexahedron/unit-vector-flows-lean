#!/usr/bin/env python3
"""Package complete bounded compiler evidence for native continuation class constancy.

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
bootstrap_spec = importlib.util.spec_from_file_location(
    "jain_constancy_bootstrap", HERE / "continuation_class_constancy_577a_bootstrap.py")
bootstrap = importlib.util.module_from_spec(bootstrap_spec)
assert bootstrap_spec.loader is not None
bootstrap_spec.loader.exec_module(bootstrap)

OLD_PREFIX = "JainFirst.Unconditional.ContinuationNativeClassLocalConstancy."
MODULE_PREFIX = "JainFirst.Unconditional.ContinuationClassLocalConstancy."
IMPLEMENTATION_ROOTS = tuple(OLD_PREFIX + name for name in (
    "Radial", "Class", "RegularWitnessRegion", "RegularWitnessClass",
    "RegularWitnessReadback", "RegularWitnessMoving",
)) + tuple(MODULE_PREFIX + name for name in ("Topology", "Main", "Consumer"))
AUDIT_ROOT = MODULE_PREFIX + "Audit"
ACTION = "transverse-test-image--continuation-class-local-constancy"
WORKFLOW_PATH = ".github/workflows/continuation-class-constancy-577a.yml"
EXPORTER_PATH = "tools/lean/continuation_class_constancy_577a_evidence.py"
BRANCH = "codex/continuation-class-local-constancy-20261209-577a"


def validate_contract(plan: dict, specification: dict) -> list[str]:
    expected = sorted((*IMPLEMENTATION_ROOTS, AUDIT_ROOT))
    if (specification["action"] != ACTION
            or sorted(specification["roots"]) != sorted(IMPLEMENTATION_ROOTS)
            or specification["audits"] != [AUDIT_ROOT]):
        raise ValueError("The scoped evidence contract requires the reviewed nine implementation/consumer roots and audit")
    if plan["roots"] != expected or plan["audits"] != specification["audits"]:
        raise ValueError("Build did not use this contribution's exact owned/audit roots")
    return expected


def portable_provenance(state: Path, identity: dict, source_commit: str) -> tuple[dict, dict]:
    directory = state / bootstrap.PROVENANCE_NAME
    outcome = os.environ.get("PORTABLE_RESTORE_OUTCOME")
    cache_key = os.environ.get("RESTORED_CACHE_KEY", "")
    if outcome == "success":
        if cache_key:
            raise ValueError("Portable fallback was used despite a matched Actions cache")
        receipt = bootstrap.read_saved_provenance(directory, identity, source_commit)
        files = {"portable-bootstrap/" + name: directory / name
                 for name in bootstrap.PROVENANCE_FILES}
        block = {
            "used": True, "provenance_prefix": "portable-bootstrap/",
            "receipt_file": "portable-bootstrap/receipt.json",
            "receipt_sha256": ci.digest(directory / "receipt.json"),
            "producer_repository": receipt["repository"],
            "producer_run_id": receipt["run_id"], "producer_run_attempt": receipt["run_attempt"],
            "producer_source_commit": receipt["source_commit"],
            "producer_workflow_path": receipt["workflow_path"],
            "artifact_id": receipt["artifact_id"], "artifact_name": receipt["artifact_name"],
            "archive_sha256": receipt["archive_sha256"],
            "checkpoint_sha256": receipt["checkpoint_sha256"],
            "abi_key": receipt["abi_key"], "restore_exit_code": receipt["restore_exit_code"],
            "cache_binary_files_included": False,
        }
        return block, files
    if directory.exists():
        raise ValueError("Unexpected portable restore provenance without a successful restore step")
    if os.environ.get("GITHUB_ACTIONS") == "true" and not (outcome == "skipped" and cache_key):
        raise ValueError("Hosted evidence requires a matched Actions cache or verified portable fallback")
    return {"used": False, "reason": "matched-actions-cache" if cache_key else "local-no-bootstrap",
            "actions_cache_matched_key": cache_key, "cache_binary_files_included": False}, {}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--state", type=Path, default=Path(".lean-ci"))
    parser.add_argument("--contribution", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check-plan", action="store_true",
                        help="Validate exact scope before any expensive dependency build")
    args = parser.parse_args()
    repo, state = args.repo.resolve(), args.state.resolve()
    contribution = args.contribution.resolve()
    if args.check_plan:
        plan = json.loads((state / "plan.json").read_text())
        expected = validate_contract(plan, json.loads(contribution.read_text()))
        ci.check_sources(repo, plan)
        print(json.dumps({"status": "exact-owned-scope-verified", "roots": expected,
                          "source_commit": plan["source_commit"]}))
        return
    if args.output is None:
        parser.error("--output is required when packaging compiler evidence")
    latest = json.loads((state / "latest.json").read_text())
    run = Path(latest["run"]).resolve()
    if run.parent != state / "runs":
        raise ValueError("Build run is outside the task's state directory")
    plan = json.loads((run / "plan.json").read_text())
    specification = json.loads(contribution.read_text())
    expected = validate_contract(plan, specification)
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
    if os.environ.get("GITHUB_ACTIONS") == "true":
        if (os.environ.get("GITHUB_SHA") != source_commit
                or os.environ.get("GITHUB_EVENT_NAME") != "push"
                or os.environ.get("GITHUB_REF") != "refs/heads/" + BRANCH):
            raise ValueError("Hosted evidence does not come from this contribution's exact push source")
    identity = ci.identity(repo)
    if summary["identity"] != identity:
        raise ValueError("Build/compiler identity changed before packaging")
    portable_restore, portable_files = portable_provenance(state, identity, source_commit)
    if summary["status"] == "strict-roots-passed-review-required":
        inherited = json.loads((run / "strict-inherited.json").read_text())
        if inherited["inputs_stable"] is not True or inherited["owned_roots"] != expected:
            raise ValueError("Passing evidence lacks stable inherited inputs for the exact owned roots")
        receipts = json.loads((run / "strict-results.json").read_text())["records"]
        if len(receipts) != len(expected) or {row["module"] for row in receipts} != set(expected):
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
    files = dict(portable_files)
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
                 EXPORTER_PATH, WORKFLOW_PATH, bootstrap.HELPER_PATH):
        path = repo / name
        files["source/" + name] = path
    files["source/" + contribution.relative_to(repo).as_posix()] = contribution
    # Every transported source/configuration/tool is read from the frozen source commit.
    # This prevents uncommitted edits from inheriting the checked commit's identity.
    import hashlib
    import subprocess
    for name, path in files.items():
        if name.startswith("source/"):
            frozen = subprocess.check_output(
                ["git", "show", source_commit + ":" + name.removeprefix("source/")], cwd=repo)
            if hashlib.sha256(frozen).hexdigest() != ci.digest(path):
                raise ValueError("Packaged source differs from the frozen commit: " + name)
    byte_inventory = {name: path.stat().st_size for name, path in sorted(files.items())}
    uncompressed = sum(byte_inventory.values())
    for name, size in byte_inventory.items():
        print("CONTINUATION_CLASS_EVIDENCE_FILE_BYTES_577A " + json.dumps(
            {"path": name, "bytes": size}, sort_keys=True))
    print("CONTINUATION_CLASS_EVIDENCE_SIZE_577A " + json.dumps({
        "source_commit": source_commit, "build_status": summary["status"],
        "file_count": len(byte_inventory), "uncompressed_bytes": uncompressed,
        "uncompressed_budget_bytes": 2 * 1024**3,
        "compressed_budget_bytes": 128 * 1024**2,
    }, sort_keys=True), flush=True)
    if uncompressed > 2 * 1024**3:
        raise ValueError("Scoped evidence exceeds its 2 GiB uncompressed budget")
    args.output.mkdir(parents=True, exist_ok=True)
    inventory = {name: {"sha256": ci.digest(path), "bytes": path.stat().st_size}
                 for name, path in files.items()}
    manifest = {
        "schema": "continuation-class-constancy-scoped-evidence-577a/v1",
        "identity": identity, "source_commit": source_commit,
        "producer": {key: os.environ.get(key) for key in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
            "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME", "GITHUB_SHA", "PR_HEAD_SHA", "BASE_SHA",
            "CHECKED_BASE_SHA", "GITHUB_REF", "GITHUB_WORKFLOW")},
        "action": specification["action"], "owned_roots": expected,
        "audit_roots": specification["audits"], "build_status": summary["status"],
        "strict_results_present": (run / "strict-results.json").is_file(),
        "borrowed_inventory_present": (run / "strict-inherited.json").is_file(),
        "borrowed_dependency_files_included": False,
        "portable_restore": portable_restore,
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

