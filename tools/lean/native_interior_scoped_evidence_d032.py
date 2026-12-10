#!/usr/bin/env python3
"""Bind and package the native interior-stratum contribution's compiler evidence.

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
PROOF_HEAD = "7db3736d5173ddd647dcea77ec7c99486326985a"
ABI_KEY = "46bc52e7df9951794fac271d46a5013a"
PREFIX = "JainFirst.Unconditional.NativeInteriorCharts."
ROOTS = [
    PREFIX + 'BaseForwardPhysicalCore',
    PREFIX + 'BaseRank',
    PREFIX + 'BaseRankUpper',
    PREFIX + 'BaseSlice',
    PREFIX + 'BaseStratum',
    PREFIX + 'ChartIndex',
    PREFIX + 'ClassOpen',
    PREFIX + 'ConsumerD032',
    PREFIX + 'LocalDimension',
    PREFIX + 'OpenChart',
    PREFIX + 'Ordinary',
    PREFIX + 'ProperSlice',
    PREFIX + 'ProperStratum',
    PREFIX + 'RetainedTrineChart',
    PREFIX + 'RetainedTrineStratum',
    PREFIX + 'Selected',
    PREFIX + 'StageClass',
    PREFIX + 'StratumTransport',
]
AUDITS = [PREFIX + "AuditD032"]
CONTRIBUTION = "ci/lean/contributions/native-interior-charts-d032.json"
HELPER = "tools/lean/native_interior_scoped_evidence_d032.py"
WORKFLOW = ".github/workflows/native-interior-scoped-check-d032.yml"
DONOR_RECEIPT = "native-interior-d032-donor.json"
# These are the independently reviewed current proof/common-control bytes.
# PROOF_HEAD retains the original reviewed ancestry anchor; compiler repairs
# are identified by their current hashes below and their saved review records.
PINNED = {
    "JainFirst/Unconditional/NativeInteriorCharts/BaseForwardPhysicalCore.lean": "50a1b8e4dae09f5d9c0f01b1eb96d001df484835f575e996870cf1eee58407e0",
    "JainFirst/Unconditional/NativeInteriorCharts/BaseRank.lean": "0bba43e28c2eb6d86467503a2fa1897f82600bb815ecd17d2a1ceaddf6ed46c4",
    "JainFirst/Unconditional/NativeInteriorCharts/BaseRankUpper.lean": "ca7f52cd7b2a233a457092d7b22d0659076c5bd7a1b0c8f8e9130178c37ae4a8",
    "JainFirst/Unconditional/NativeInteriorCharts/BaseSlice.lean": "883d2f879a7eb9129a9cdbc0bba6f6b3829c839e8e886ccc758fb27c999050d5",
    "JainFirst/Unconditional/NativeInteriorCharts/BaseStratum.lean": "646cf0fd44a02194ccab83f50a436ccc4ab54e11b14c2cbade41e05273de819a",
    "JainFirst/Unconditional/NativeInteriorCharts/ChartIndex.lean": "be5f16156f5c04a6f6f2b7608a3dd38b662ca83ea9d3f3a87c5a1471edb33d14",
    "JainFirst/Unconditional/NativeInteriorCharts/ClassOpen.lean": "0fcef573eb0a753ca40b78fe07e03c84b4bbccfa80031e23c48145881b2ac9f1",
    "JainFirst/Unconditional/NativeInteriorCharts/ConsumerD032.lean": "a2201fb2b4fffe6a20e040026a83530f03a901cdc2c01a1f7ff9706eea3cd226",
    "JainFirst/Unconditional/NativeInteriorCharts/LocalDimension.lean": "8083a8234f7f403e039d1b402e62ebee8a66e4fa0628ca1c61a4dedf755f1fd9",
    "JainFirst/Unconditional/NativeInteriorCharts/OpenChart.lean": "45ce4039a487bc921cfa699562ef076138292a3cbb2663f6b40aa99310b7397c",
    "JainFirst/Unconditional/NativeInteriorCharts/Ordinary.lean": "84e1ee8ec7e361a9b3383603266476b9f229f4978f1b30f3e7934b0088cf019a",
    "JainFirst/Unconditional/NativeInteriorCharts/ProperSlice.lean": "cb925c7c885deb571e6c0411bd70236a8fef1c5bbe1dc8c92d54a320f0b45d78",
    "JainFirst/Unconditional/NativeInteriorCharts/ProperStratum.lean": "b3d56895ca5ed65021f71ed73c3299331b74653a2d8afc9a81545c77e44cc4cf",
    "JainFirst/Unconditional/NativeInteriorCharts/RetainedTrineChart.lean": "0b966313e8c38091474d2caaf5e1db0af05ae0e9eb358960f63a63ae00426a95",
    "JainFirst/Unconditional/NativeInteriorCharts/RetainedTrineStratum.lean": "0dd90c010b3d90c83e046bf28989bc754e3d2dfd157c3a390fa1d2345c44328d",
    "JainFirst/Unconditional/NativeInteriorCharts/Selected.lean": "5766ef495460f1cc867d6d3ff1b7b6d9780abf505a051e829a3069c0c055c16b",
    "JainFirst/Unconditional/NativeInteriorCharts/StageClass.lean": "d9b209fcdf75790a0444537c15254d1b6be151cdf66873f3cf22caf6c8160300",
    "JainFirst/Unconditional/NativeInteriorCharts/StratumTransport.lean": "5bb8c12d942ad330a3d84c04622d80354c408f4c2d3cf60ef383db4f49f38c9d",
    "JainFirst/Unconditional/NativeInteriorCharts/AuditD032.lean": "38b7b4db406f3338ebd52d1f125eeb5c645f7f5f427445cc71aa8c0a73d6aa2e",
    "ci/lean/contributions/native-interior-charts-d032.json": "0b1526c68128b5a6e39da112508f3c2f7e24cbbe6b298601353fd935d6432d3a",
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
    if (specification.get("action") != "ordinary-low-dimensional-compactification--boundary-interior-charts"
            or specification.get("roots") != ROOTS or specification.get("audits") != AUDITS):
        raise ValueError("Contribution differs from the original exact nineteen-root scope")
    if os.environ.get("GITHUB_ACTIONS") != "true":
        raise ValueError("This scoped producer requires the real hosted PR environment")
    if (os.environ["GITHUB_REPOSITORY"] != REPOSITORY
            or os.environ["GITHUB_EVENT_NAME"] != "pull_request"
            or os.environ["PR_NUMBER"] != "160"
            or os.environ["PR_HEAD_REF"] != "codex/paper-frontier-20261209-d032"):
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
        "schema": "native-interior-scoped-check-evidence-d032/v1",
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
