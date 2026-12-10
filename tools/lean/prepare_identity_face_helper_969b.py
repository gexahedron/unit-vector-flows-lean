#!/usr/bin/env python3
"""Bind the helper to one committed proof snapshot; never edit proof sources."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
CONFIG = ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
          "tools/lean/ci.py", "tools/lean/local_ci.py", "tools/lean/lean_gate.py"]
INDEX_FRONTIER = [
    "JainFirst.NativeInterface.V2.OrdinaryStripIndex",
    "JainFirst.Unconditional.CrossBlock.Interface",
    "JainFirst.Unconditional.CrossBlock.MatchedChain",
    "JainFirst.Unconditional.CrossBlock.TotalIndex",
    "JainFirst.Unconditional.CrossBlock.Energy.ChainIndex",
    "JainFirst.Unconditional.CrossBlock.Energy.ChordAngles",
    "JainFirst.Unconditional.CrossBlock.Energy.ChordSquare",
    "JainFirst.Unconditional.CrossBlock.Energy.FamilyCaps",
    "JainFirst.Unconditional.CrossBlock.Energy.PairArea",
    "JainFirst.Unconditional.CrossBlock.Energy.PairReduction",
    "JainFirst.Unconditional.CrossBlock.Energy.PrescribedEndIndex",
    "JainFirst.Unconditional.CrossBlock.Energy.Selection",
    "JainFirst.Unconditional.CrossBlock.Energy.StripIndexFormula",
    "JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily",
    "JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts",
    "JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements",
    "JainFirst.Pairwise.CylindricalGraphFredholmTransversality",
]
WEIGHT_FRONTIER = [
    "JainFirst.Floer.CompactControlledSquareHomotopy",
    "JainFirst.Pairwise.NativeCylindricalBrokenCharacters",
    "JainFirst.Pairwise.NativeCylindricalBrokenCharactersBackground",
    "JainFirst.Pairwise.NativeCylindricalBrokenCharactersTrace",
    "JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper",
    "JainFirst.Pairwise.NativeGraphCylinder",
    "JainFirst.Pairwise.NativeGraphImageCoefficients",
    "JainFirst.Pairwise.NativeImageCylinderCoefficients",
    "JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing",
    "JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry",
    "JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView",
    "JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Class",
    "JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation",
    "JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.UpperTransport",
    "JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.View",
]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-repo", type=Path, required=True)
    p.add_argument("--source-commit", required=True)
    p.add_argument("--contribution", default="ci/lean/contributions/identity-face-count-20261210-969b.json")
    args = p.parse_args()
    if not re.fullmatch(r"[0-9a-f]{40}", args.source_commit):
        raise ValueError("An immutable full proof commit is required")
    source = args.source_repo.resolve()

    def content(path):
        return subprocess.check_output(["git", "show", args.source_commit + ":" + path], cwd=source)

    def blob(path):
        return subprocess.check_output(["git", "rev-parse", args.source_commit + ":" + path],
                                       cwd=source, text=True).strip()

    proof = json.loads(content(args.contribution))
    if proof["action"] != "continuation-homotopies--identity-face-count":
        raise ValueError("Contribution action differs")
    if not 1 <= len(proof["roots"]) <= 12 or len(proof["audits"]) != 1:
        raise ValueError("Expected bounded implementation roots and one exhaustive Audit")
    owned = proof["roots"] + proof["audits"]
    if len(set(owned)) != len(owned) or any(
        not m.startswith("JainFirst.Unconditional.ContinuationIdentityFace.") for m in owned
    ):
        raise ValueError("Owned module inventory is duplicate or outside the action namespace")
    stages = [{"name": "stationary-index-frontier", "max_modules": 20,
               "modules": INDEX_FRONTIER},
              {"name": "cylindrical-stationary-weight-frontier", "max_modules": 20,
               "modules": WEIGHT_FRONTIER}]
    # V1 carried a broad retained-energy import. Later snapshots can use the
    # existing narrow endpoint/transversality modules without compiling it.
    if any(b"import JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndex\n"
           in content(module.replace(".", "/") + ".lean") for module in owned):
        stages.append({"name": "optional-retained-energy-import", "max_modules": 2,
                       "modules": ["JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndexCore",
                                   "JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberEnergyIndex"]})
    frontier = [m for stage in stages for m in stage["modules"]]
    modules = {}
    for module in sorted(set(frontier + owned)):
        path = module.replace(".", "/") + ".lean"
        data = content(path)
        imports = set()
        for line in data.decode().splitlines():
            match = re.match(r"^(?:public\s+)?import\s+(?:all\s+)?(.+)$", line)
            if match:
                names = match.group(1).split("--")[0].split()
                if not all(re.fullmatch(r"[A-Za-z0-9_'.]+", n) for n in names):
                    raise ValueError("Unexpected import syntax in " + module)
                imports.update(names)
        modules[module] = {"git_blob": blob(path), "sha256": hashlib.sha256(data).hexdigest(),
                           "imports": sorted(imports)}
    control = {
        "schema": "identity-face-bounded-compiler-control-969b/v1",
        "purpose": "Verification-only helper; keep independently mergeable proof sources separate",
        "source_commit": args.source_commit,
        "compiler_sha256": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
        "abi_key": "46bc52e7df9951794fac271d46a5013a",
        "configuration_sha256": {name: hashlib.sha256(content(name)).hexdigest() for name in CONFIG},
        "proof": {"contribution": args.contribution,
                  "contribution_git_blob_sha": blob(args.contribution), "expected": proof},
        "verification_files": {},
        "warmup_stages": stages,
        "modules": modules,
        "donor": {"run": 48540325453, "attempt": 1, "artifact": 16405536736,
                  "source": "a12d704ca6acfa7f1b806e1fa334b091135061a1",
                  "helper": "7448ac2067c0d9d643cdb03e47f7547d2418c246",
                  "zip_sha256": "fc270efe24dd4f17c3c1e0a7b936ca6b5ba5d38d42321385009b20102b358ac6",
                  "checkpoint_sha256": "0323d745703e4f98d91a2eed5f9aad613c179fdc2cf2aa601bb06afcc6be9fdd",
                  "conclusion": "failure",
                  "diagnostic_artifact": 16405526229,
                  "diagnostic_zip_sha256": "dde1243eedb7e808d44570191cb7e8cbff078dbe7283272ee2cdff66c9b02559",
                  "status_artifact": 16405442001,
                  "status_zip_sha256": "f3a248a29cf16c2331cf81aac53130ddcee9ecee70d22570a08e5e4b4d2f0ed6",
                  "acceptance": "authenticated bounded dependency progress only; no inherited fresh Audit"},
        "no_unbounded_cold_dependencies": True,
        "acceptance": "Requires fresh compiler evidence, exhaustive axiom audit and independent original-contract review",
    }
    target = ROOT / "ci/cache-transport/identity-face-969b.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(control, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"control": str(target), "source_commit": args.source_commit,
                      "owned_roots": len(proof["roots"]), "audits": len(proof["audits"]),
                      "frontier_modules": len(frontier)}, indent=2))


if __name__ == "__main__":
    main()
