#!/usr/bin/env python3
"""Bind and package the continuation breaking value-uniqueness contribution's compiler evidence.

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
PROOF_HEAD = "8657d7b9cd522c188d968a8cafa7407a5627bcf7"
ABI_KEY = "46bc52e7df9951794fac271d46a5013a"
PREFIX = "JainFirst.Unconditional.ContinuationBreakingValueUniqueness."
ROOTS = [PREFIX + name for name in (
    "Core", "Family", "Classes", "Paper")]
AUDITS = [PREFIX + "Audit"]
CONTRIBUTION = "ci/lean/contributions/continuation-breaking-value-uniqueness-573d.json"
HELPER = "tools/lean/continuation_breaking_value_uniqueness_evidence_573d.py"
WORKFLOW = ".github/workflows/continuation-breaking-value-uniqueness-check-573d.yml"
DONOR_RECEIPT = "breaking-value-uniqueness-573d-donor.json"
# These are the independently reviewed current proof/common-control bytes.
# PROOF_HEAD retains the original reviewed ancestry anchor; compiler repairs
# are identified by their current hashes below and their saved review records.
PINNED = {
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Core.lean": "4c8a25f222e16753bc6fc156acbeb84da283c407113836d71fdaa086f8e1f5af",
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Family.lean": "e23f1453c5263070a182308f2ad9440696bfceaa87677f331acce3a46c509630",
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Classes.lean": "30b8aba1b29b8cd0719d9e2be4e04fdaf16b88eb1d748b537e2c420f9dbb7eac",
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Paper.lean": "115c3e93523e922dbfdf237d14f5349c2dfc10d2b2ff23006b8954a84fcc644b",
    "JainFirst/Unconditional/ContinuationBreakingValueUniqueness/Audit.lean": "732abeac4885ad4ec64d962d9ba4cc1da78545e553993d509174fe10aaf98e88",
    "ci/lean/contributions/continuation-breaking-value-uniqueness-573d.json": "f6760a3b8f41f6a2aa2fe645bf2a07f4af2513463bb31469e39f588ef3d37a32",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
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
    if (specification.get("action") != "continuation-maps--breaking-value-uniqueness"
            or specification.get("roots") != ROOTS or specification.get("audits") != AUDITS):
        raise ValueError("Contribution differs from the original exact five-root scope")
    if os.environ.get("GITHUB_ACTIONS") != "true":
        raise ValueError("This scoped producer requires the real hosted PR environment")
    if (os.environ["GITHUB_REPOSITORY"] != REPOSITORY
            or os.environ["GITHUB_EVENT_NAME"] != "pull_request"
            or os.environ["PR_NUMBER"] != "199"
            or os.environ["PR_HEAD_REF"] != "astra-573d-paper-gap"):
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
        "schema": "continuation-breaking-value-uniqueness-scoped-check-evidence-573d/v1",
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
