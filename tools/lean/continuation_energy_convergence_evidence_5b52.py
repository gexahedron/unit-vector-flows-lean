#!/usr/bin/env python3
"""Bind and package the continuation energy-convergence contribution's compiler evidence.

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
PROOF_HEAD = "4e7b6fb2dd37ad18123200d8c87c4143ef2ed8a4"
ABI_KEY = "46bc52e7df9951794fac271d46a5013a"
PREFIX = "JainFirst.Unconditional.ContinuationEnergyConvergence."
ROOTS = ['JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact', 'JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage', 'JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer', 'JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature', 'JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison', 'JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison', 'JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic', 'JainFirst.Unconditional.ContinuationEnergyConvergence.Family', 'JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract', 'JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison', 'JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit', 'JainFirst.Unconditional.ContinuationEnergyConvergence.Paper', 'JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue', 'JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound', 'JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy', 'JainFirst.Unconditional.ContinuationEnergyConvergence.Readout', 'JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies', 'JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral', 'JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2', 'JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2']
AUDITS = [PREFIX + "Audit"]
CONTRIBUTION = "ci/lean/contributions/continuation-energy-convergence-20261209-5b52.json"
HELPER = "tools/lean/continuation_energy_convergence_evidence_5b52.py"
WORKFLOW = ".github/workflows/continuation-energy-convergence-check-5b52.yml"
DONOR_RECEIPT = "energy-convergence-5b52-donor.json"
# Exact candidate source/common-control bytes for this scoped diagnostic.
# Publication requires independent review of these controls; these hashes do not
# establish mathematical acceptance. PROOF_HEAD is the durable original ancestry anchor.
PINNED = {
    "JainFirst/Unconditional/ContinuationEnergyConvergence/Consumer.lean": "fb38e75a773b46d44005d2947e2f2ecbe6c7503adfecbbf8e719e5773768af84",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/CoefficientCompact.lean": "8a0d9fea4786d77296a75dded04bcf8dc80099162ce8c6f5a524252ef608a92d",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/CompactImage.lean": "e2c439a7ec7ec0b411f450a491cfdb572f812079cdb04ae3677137d28ef8663d",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/Curvature.lean": "14fd674e48fa3af098350cf2f7f707005b4a10c19da2208bc5c9b992324e48d6",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/DensityComparison.lean": "3cf7507c2856ad1b60b714dd30db3d580d457313c034a5fc90a70e96adda2d43",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/EnergyComparison.lean": "e926fa4a6aff636d74ce2424aa7b1b92f5634aecf79a1dfde03235eeb07d6dc2",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/EnergyQuadratic.lean": "8497704795bf870e4b305033e548dd4a27436e3697231cb9a7dd983ae045b8d1",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/Family.lean": "266735ba28d90deeb45853659396e66cbb003e31e217c43bf5cfdf800c8f17e0",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/FamilyContract.lean": "29bdccd6086a3b321bf04eccdad4869e72d01a46543251c2a6022751a2f04a5b",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/FramedEnergyComparison.lean": "adfb54f223a5ee70bce4de1776409c299e137c00e3902278f2571b2840b20204",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/NeckLimit.lean": "614bf26d6c203a4437812d79f7dc7653cc878185b18ff001ea0be9b7982f90ef",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/Paper.lean": "05bc58ad450b603390c4b614b7d421bceb5dff6ce2d5d4e17a66be2a82708d2b",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/Preglue.lean": "7c988651e1fc470cd6b432acecf804d385a5e2444ec5f92cbff3a17c520822ab",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/PreglueBound.lean": "5ca0cc0a7e68b9298b0d75b59ae5c9eca14347d753bc9d8ef35d3c8202074fe8",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/PreglueEnergy.lean": "ae721fa0961b7a73c67b92f3d041e80fc5ed7989025f47926a7a5839f9a8649c",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/Readout.lean": "ce255ccbb6d2e5a73cb9fcc6aea08e106ff297531aa3583801f8b4fa33345848",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/RetainedFamilies.lean": "8930ce81361abbd247f7bd4467cb7df3a8304f55d1d66be93dfc77e494ace441",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/SpliceIntegral.lean": "c42a7ccb97cbcab1dcdc57addf4adf0667381d16be39bac7529a60e964031a92",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/VelocityL2.lean": "f91284ca540f3856002d99ea41352a6b6516d222fadc0507077a76f55ec0ba6d",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/WeightedL2.lean": "29f3a7e1a3316ee5487d2d08d7472e6dc121842423526655071299ef72c9e0b3",
    "JainFirst/Unconditional/ContinuationEnergyConvergence/Audit.lean": "e6d90b2d814e47a36aa17e8dfb28881d192eadbe59115e2687d9915be77c512b",
    "ci/lean/contributions/continuation-energy-convergence-20261209-5b52.json": "38e8360b20b5f46508ca77056d80cf641b78bd0e43409f5130a8950bbc0f05d0",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    ".github/workflows/lean-ci.yml": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45"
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
    if (specification.get("action") != "continuation-maps--breaking-energy-convergence"
            or specification.get("roots") != ROOTS or specification.get("audits") != AUDITS):
        raise ValueError("Contribution differs from the exact reviewed current-root scope")
    if os.environ.get("GITHUB_ACTIONS") != "true":
        raise ValueError("This scoped producer requires the real hosted PR environment")
    if (os.environ["GITHUB_REPOSITORY"] != REPOSITORY
            or os.environ["GITHUB_EVENT_NAME"] != "pull_request"
            or os.environ["PR_NUMBER"] != "195"
            or os.environ["PR_HEAD_REF"] != "codex/continuation-energy-convergence-20261209-5b52"):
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
        "schema": "continuation-energy-convergence-scoped-check-evidence-5b52/v1",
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
