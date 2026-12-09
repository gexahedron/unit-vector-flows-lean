#!/usr/bin/env python3
"""Bind and package the continuation finite-energy contribution's compiler evidence.

This changes no common build or acceptance gate. Borrowed dependencies are
represented by the original inherited/input inventories. All fresh owned
outputs, full logs, source and control bytes are retained for independent review.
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

REPOSITORY = "gexahedron/unit-vector-flows-lean"
PROOF_HEAD = "a85dae74dca74188be2acc09288f8dc205b528cc"
ABI_KEY = "46bc52e7df9951794fac271d46a5013a"
PREFIX = "JainFirst.Unconditional.ContinuationFiniteEnergy."
ROOTS = [PREFIX + name for name in (
    "FramedEnergy", "PreglueLp", "PreglueComponents", "Compact", "Moving", "Paper")]
AUDITS = [PREFIX + "Audit"]
CONTRIBUTION = "ci/lean/contributions/continuation-finite-energy-4210.json"
HELPER = "tools/lean/continuation_finite_energy_evidence_4210.py"
WORKFLOW = ".github/workflows/continuation-finite-energy-check-4210.yml"
DONOR_RECEIPT = "finite-energy-4210-donor.json"
# These are the independently reviewed current proof/common-control bytes.
# PROOF_HEAD retains the original reviewed ancestry anchor; compiler repairs
# are identified by their current hashes below and their saved review records.
PINNED = {
    "JainFirst/Unconditional/ContinuationFiniteEnergy/Audit.lean": "b24bb57dde9a77f8f915be8e80ca18f7b011903943c8ec461e65be1389088d79",
    "JainFirst/Unconditional/ContinuationFiniteEnergy/Compact.lean": "845d5bb6b35b0eff9f11d87451222a93483ca2976e49c0a95bdeb3da599e4ab4",
    "JainFirst/Unconditional/ContinuationFiniteEnergy/FramedEnergy.lean": "334778ff209113dd6d306f4b5a15df666db894a7d616b75f2aa04494e978a4e2",
    "JainFirst/Unconditional/ContinuationFiniteEnergy/Moving.lean": "b33efff4c0a7b7c68272ce538d4259abf84589abaf6821a2d46af083e4bd730f",
    "JainFirst/Unconditional/ContinuationFiniteEnergy/Paper.lean": "695807494c2e6006923b63d31ae59aab023561c6feaecf1aec3711496666ad71",
    "JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueComponents.lean": "ddaf47bdc4c058bac26b15c406b035fe35d3eb950967baf7c664811613558774",
    "JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueLp.lean": "76e8fc9b30d574361fb1e4ed0c919831bc0f296b4493ac48fda8ea07ec7edf6e",
    CONTRIBUTION: "5f520740abfa34d5bf018cbb479f6e762872e875c2c4eca5c625ae8780e55f02",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    ".github/workflows/lean-ci.yml": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45",
}


def digest(path: Path) -> str:
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def verify_sources(repo: Path):
    for relative, expected in PINNED.items():
        path = repo / relative
        if path.is_symlink() or digest(path) != expected:
            raise ValueError("Reviewed source/control bytes changed: " + relative)
    source_commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    for relative in [*PINNED, HELPER, WORKFLOW]:
        committed = subprocess.check_output(
            ["git", "show", source_commit + ":" + relative], cwd=repo)
        if hashlib.sha256(committed).hexdigest() != digest(repo / relative):
            raise ValueError("Source/control bytes differ from checked commit: " + relative)
    specification = json.loads((repo / CONTRIBUTION).read_text())
    if (specification.get("action") != "continuation-maps--breaking-finite-energy"
            or specification.get("roots") != ROOTS or specification.get("audits") != AUDITS):
        raise ValueError("Contribution differs from the original exact seven-root scope")
    if os.environ.get("GITHUB_ACTIONS") != "true":
        raise ValueError("This scoped producer requires the real hosted PR environment")
    if (os.environ["GITHUB_REPOSITORY"] != REPOSITORY
            or os.environ["GITHUB_EVENT_NAME"] != "pull_request"
            or os.environ["PR_NUMBER"] != "148"
            or os.environ["PR_HEAD_REF"] != "codex/continuation-finite-energy-20261209-4210"):
        raise ValueError("Wrong producer repository, event or contribution PR")
    parents = subprocess.check_output(
        ["git", "rev-list", "--parents", "-n", "1", "HEAD"], cwd=repo, text=True).split()
    if (len(parents) != 3 or parents[0] != os.environ["GITHUB_SHA"]
            or parents[0] != source_commit or parents[2] != os.environ["PR_HEAD_SHA"]):
        raise ValueError("Checkout is not the genuine two-parent PR integration")
    subprocess.run(
        ["git", "merge-base", "--is-ancestor", os.environ["BASE_SHA"], parents[1]],
        cwd=repo, check=True)
    subprocess.run(
        ["git", "merge-base", "--is-ancestor", PROOF_HEAD, parents[2]], cwd=repo, check=True)
    common_spec = importlib.util.spec_from_file_location("jain_common_ci", repo / "tools/lean/ci.py")
    ci = importlib.util.module_from_spec(common_spec)
    assert common_spec.loader is not None
    common_spec.loader.exec_module(ci)
    identity = ci.identity(repo)
    if ci.abi_key(identity) != ABI_KEY:
        raise ValueError("Compiler/configuration identity differs from the reviewed compatible ABI")
    return ci, identity, specification, source_commit, parents[1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--state", type=Path, default=Path(".lean-ci"))
    parser.add_argument("--verify-source", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    repo, state = args.repo.resolve(), args.state.resolve()
    ci, identity, specification, source_commit, checked_base = verify_sources(repo)
    if args.verify_source:
        with Path(os.environ["GITHUB_ENV"]).open("a") as output:
            output.write(f"CHECKED_BASE_SHA={checked_base}\n")
        print(json.dumps({"checked_source": source_commit, "checked_base": checked_base,
                          "proof_source_reference": PROOF_HEAD, "pinned_files": len(PINNED),
                          "abi_key": ci.abi_key(identity)}))
        return
    if args.output is None:
        parser.error("--output is required when packaging evidence")
    latest = json.loads((state / "latest.json").read_text())
    run = Path(latest["run"]).resolve()
    if run.parent != state / "runs" or not run.name.isdigit():
        raise ValueError("Build run is outside this contribution's normal state")
    plan = json.loads((run / "plan.json").read_text())
    expected = sorted(ROOTS + AUDITS)
    if plan["roots"] != expected or plan["audits"] != AUDITS:
        raise ValueError("Build did not use this contribution's exact owned/audit roots")
    if (os.environ.get("CHECKED_BASE_SHA") != checked_base
            or plan["base"] != checked_base or plan["comparison_base"] != checked_base):
        raise ValueError("Build plan does not use the verified integration base")
    ci.check_sources(repo, plan)
    if plan["source_commit"] != source_commit:
        raise ValueError("Plan and checked source commit differ")
    summary = json.loads((run / "summary.json").read_text())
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
    for relative in [*PINNED, HELPER, WORKFLOW]:
        files["source/" + relative] = repo / relative
    donor_receipt = state / DONOR_RECEIPT
    if donor_receipt.is_file() and not donor_receipt.is_symlink():
        files["transport/" + DONOR_RECEIPT] = donor_receipt
    uncompressed = sum(path.stat().st_size for path in files.values())
    if uncompressed > 384 * 1024**2:
        raise ValueError("Scoped evidence exceeds its 384 MiB uncompressed budget")
    args.output.mkdir(parents=True, exist_ok=True)
    inventory = {name: {"sha256": digest(path), "bytes": path.stat().st_size}
                 for name, path in files.items()}
    manifest = {
        "schema": "continuation-finite-energy-scoped-check-evidence-4210/v1",
        "identity": identity, "source_commit": source_commit,
        "proof_source_reference": PROOF_HEAD,
        "producer": {key: os.environ.get(key) for key in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
            "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME", "GITHUB_SHA", "PR_HEAD_SHA", "BASE_SHA",
            "CHECKED_BASE_SHA", "PR_NUMBER", "PR_HEAD_REF")},
        "action": specification["action"], "owned_roots": expected, "audit_roots": AUDITS,
        "build_status": summary["status"],
        "strict_results_present": (run / "strict-results.json").is_file(),
        "borrowed_inventory_present": (run / "strict-inherited.json").is_file(),
        "borrowed_dependency_files_included": False,
        "incremental_cache_matched_key": os.environ.get("JAIN_BOOTSTRAP_CACHE_KEY"),
        "pinned_donor_run": 48169698680, "pinned_donor_attempt": 1,
        "pinned_donor_artifact": 16223281123,
        "donor_receipt_present": "transport/" + DONOR_RECEIPT in files,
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
            if digest(path) != inventory[name]["sha256"]:
                raise ValueError(f"Evidence changed while packaging: {name}")
    if archive.stat().st_size > 128 * 1024**2:
        raise ValueError("Scoped evidence exceeds its 128 MiB transfer budget")
    (args.output / "evidence.sha256").write_text(f"{digest(archive)}  evidence.tar.gz\n")
    print(json.dumps({"archive": str(archive), "bytes": archive.stat().st_size,
                      "sha256": digest(archive), "build_status": summary["status"],
                      "files": len(files)}))


if __name__ == "__main__":
    main()
