#!/usr/bin/env python3
"""Bind the original bubble contract and unchanged, already present donors."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent
BASE = "955a0083379ff33fa7b0405ab27ae731784b13f3"
BUBBLE_ACCEPTED = "8ba477c69b4a9a16a9911f3aa651f0b89b4c01d8"
ACTION = "continuation-homotopies--parameter-bubble-extraction"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def sha(data):
    return hashlib.sha256(data).hexdigest()


base_catalogue = json.loads(git("show", f"{BASE}:blueprint/atomic/catalogue.json"))
original = next(n for n in base_catalogue["nodes"] if n["id"] == ACTION)
current = next(n for n in json.loads((ROOT / "blueprint/atomic/catalogue.json").read_text())["nodes"]
               if n["id"] == ACTION)
assert current == original, "Original action changed: inspect before rebinding."

equation = json.loads((OUT.parent / "proof-reduction-3282-equation/equation-passage-source-bindings.json").read_text())
shared = [s["path"] for s in equation["sources"]]
extra = [
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/FamilyEnergy.lean",
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/FamilyEnergyReference.lean",
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedReading.lean",
    "JainFirst/Pairwise/CylindricalGraphBraneAttachment.lean",
    "JainFirst/Unconditional/ContinuationBubbles/SelectedWindowsCore.lean",
    "JainFirst/Unconditional/ContinuationBubbles/RescalingCases.lean",
    "JainFirst/Unconditional/ContinuationBubbles/RescalingPlaneLimit.lean",
    "JainFirst/Unconditional/ContinuationBubbles/RescalingOpenHalfPlane.lean",
    "JainFirst/Unconditional/ContinuationBubbles/RescalingHalfPlaneLimit.lean",
    "JainFirst/Unconditional/ContinuationBubbles/RescalingWindows.lean",
    "JainFirst/Unconditional/ContinuationBubbles/BoundaryNativeReadoutMass.lean",
    "JainFirst/Unconditional/ContinuationBubbles/InteriorMass.lean",
    "JainFirst/Unconditional/ContinuationBubbles/BoundaryFrozenGraph.lean",
    "JainFirst/Unconditional/ContinuationBubbles/BoundaryDiscFinish.lean",
    "JainFirst/Unconditional/CrossBlock/Compactness/SphereRemoval.lean",
    "JainFirst/Unconditional/CrossBlock/Compactness/HalfPlaneDisc.lean",
    "JainFirst/StripCompactnessRescaling.lean",
    "JainFirst/Unconditional/ContinuationBubbles/RescalingConcentration.lean",
    "JainFirst/Unconditional/CrossBlock/Compactness/DensityBound.lean",
    "JainFirst/Unconditional/ContinuationBubbles/BoundaryNativeReadoutGeometry.lean",
    "JainFirst/Unconditional/ContinuationCentralSmallEnergy/NativeFibreArea.lean",
]
records = []
for path in dict.fromkeys(shared + extra):
    data = (ROOT / path).read_bytes()
    assert data == git("show", f"{BASE}:{path}"), path
    old_result = subprocess.run(["git", "show", f"{BUBBLE_ACCEPTED}:{path}"],
                                cwd=ROOT, capture_output=True)
    old = old_result.stdout if old_result.returncode == 0 else None
    records.append({"path": path, "sha256": sha(data),
                    "gitBlob": git("rev-parse", f"{BASE}:{path}").decode().strip(),
                    "matchesIntegrationBase": True,
                    "matchesAcceptedFixedBubbleSource": old == data})

# Check that the added generic bubble results lie in the accepted root's
# transitive source import closure; no fresh compiler receipt is implied.
accepted_root = "JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePaper"
pending = [accepted_root]
seen = set()
while pending:
    module = pending.pop()
    if module in seen or not module.startswith("JainFirst"):
        continue
    seen.add(module)
    path = module.replace(".", "/") + ".lean"
    text = git("show", f"{BUBBLE_ACCEPTED}:{path}").decode()
    pending.extend(re.findall(r"^(?:public )?import (?:all )?([A-Za-z0-9_.]+)", text, re.M))

generic_paths = extra[4:]
assert all(p.removesuffix(".lean").replace("/", ".") in seen for p in generic_paths)
assert all(r["matchesAcceptedFixedBubbleSource"] for r in records if r["path"] in generic_paths)

payload = {
    "schema": "homotopy-bubble-extraction-source-review-v1",
    "date": "2026-12-11", "integrationBase": BASE,
    "originalAction": original,
    "originalActionSha256": sha(json.dumps(original, ensure_ascii=False,
                                             sort_keys=True, separators=(",", ":")).encode()),
    "proposedRetirements": [ACTION], "newActions": [],
    "freshLeanAcceptanceClaimed": False,
    "mathematicalVerdict": "PASS: complete original-contract source-level deduction; independent mathematical review passed; no new Lean acceptance claimed",
    "primaryReviewSha256": sha((OUT / "bubble-extraction-review.md").read_bytes()),
    "acceptedFixedBubbleSource": {
        "commit": BUBBLE_ACCEPTED,
        "record": "blueprint/evidence/actual-continuation-bubble-extraction.json",
        "root": accepted_root,
        "reachableProjectModules": len(seen),
        "additionalGenericDonorCount": len(generic_paths),
        "allAdditionalGenericDonorsReachableAndUnchanged": True,
    },
    "externalSource": {
        "repository": "TauCetiProject/TauCeti",
        "commit": "aa3cfad1274c06cff25f2b58848498b3c3f68d0f",
        "path": "TauCeti/MeasureTheory/Integral/EnergyConcentration.lean",
        "sha256": "b541fe3d95a0a107a9585b9ace7f044a7fcb9caf7314e3a538b9bb81ac3c62e9",
        "readEntireFile": True, "dependencyUpgradeRequired": False,
        "declarations": [
            "TauCeti.exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball",
            "TauCeti.integrableOn_of_le_mul_add",
            "TauCeti.setIntegral_le_mul_measureReal_add_setIntegral_of_le",
        ],
    },
    "sources": records,
}
(OUT / "bubble-extraction-source-bindings.json").write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"sources": len(records), "originalActionSha256": payload["originalActionSha256"],
                  "acceptedBubbleClosure": len(seen), "genericDonors": len(generic_paths)}))
