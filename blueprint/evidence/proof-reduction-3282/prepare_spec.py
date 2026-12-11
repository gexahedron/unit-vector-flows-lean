#!/usr/bin/env python3
"""Bind the reviewed one-action deduction to the exact integration parent."""
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
D = Path(__file__).resolve().parent
BASE = "955a0083379ff33fa7b0405ab27ae731784b13f3"
ACTION = "continuation-homotopies--composition-preglue"
data = json.loads(subprocess.check_output(["git", "show", BASE + ":blueprint/milestones.json"], cwd=ROOT))
nodes = {n["id"]: n for n in data["nodes"]}
binding = json.loads((D / "composition-preglue-source-bindings.json").read_text())
assert nodes[ACTION] == binding["originalAction"]
assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip() == BASE

requirements = {
    "JainFirst/Unconditional/CylindricalAlignedMembers/Readback.lean": ["retainedData_hamiltonian_zero"],
    "JainFirst/Native/GluingConstantStrip.lean": ["chord_constant_of_zeroHamiltonian"],
    "JainFirst/Unconditional/ContinuationWeight/ZeroHEndRates.lean": ["exists_zeroHEndRateWitness"],
    "JainFirst/Unconditional/ContinuationBreakingPreglue/EndCoordinates.lean": ["zeroHCoordinatesOfChart", "nonempty_zeroHCoordinates"],
    "JainFirst/Unconditional/ContinuationBreakingPreglue/ClassesMoving.lean": ["nonempty_movingCoordinates", "nonempty_movingCollarCoordinates"],
    "JainFirst/Pairwise/CylindricalGraphFredholmTransversality.lean": ["retained_outgoing_tangent_isCompl", "retained_incoming_tangent_isCompl"],
    "JainFirst/Unconditional/ContinuationBreakingPreglue/Coordinates.lean": ["tendsto_stripMap_atTop_of_face", "tendsto_stripMap_atBot_of_face", "compactifyStrip", "continuous_compactifyStrip", "compactifyStrip_stripParameter", "compactifyStrip_start", "compactifyStrip_finish", "chartPreglue_neck_mem"],
    "JainFirst/StripGluingPreglue.lean": ["chartPreglue", "chartPreglue_left", "chartPreglue_right"],
    "JainFirst/StripGluingSmooth.lean": ["eventually_commonChart_preglue_mem_target", "eventually_contMDiffOn_chartPreglue"],
    "JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean": ["lowerTrack_left", "lowerTrack_right", "lowerTrack_middle"],
    "JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean": ["translatedData"],
    "JainFirst/Floer/CompactStripShift.lean": ["compactStripShift", "stripMap_compactStripShift"],
    "JainFirst/Floer/ContinuationCore.lean": ["ContinuationStrip"],
}
checks = []
for path, names in requirements.items():
    text = (ROOT / path).read_text()
    for name in names:
        hit = re.search(r"(?m)^[ \t]*(?:@\[[^\n]*\][ \t]*)*(?:(?:noncomputable|private|protected)[ \t]+)*(def|theorem|lemma|structure|abbrev)[ \t]+" + re.escape(name) + r"(?=\s|\{|\(|:|\[)", text)
        assert hit, (path, name)
        checks.append({
            "path": path, "declaration": name, "kind": hit.group(1),
            "line": text.count("\n", 0, hit.start(1)) + 1,
            "role": "Exact source ingredient in the reviewed composition-preglue deduction",
            "materialHypotheses": "Original selected zero-H datum and full common chord, actual transverse branes, native smooth component maps and full end limits; chart target membership on the buffered neck only; exact lowerTrack and compactified exterior identities. Full hypotheses and their applications are checked in composition-preglue-review.md and the independent review. No original equation, weighted residual, inverse, class, index or uniqueness conclusion is inferred from this construction.",
        })

evidence = (
    "The original composition preglue is the literal chartPreglue of the same selected K components. "
    "Its complete construction follows from the actual zero-H matched chord, the existing transverse boundary chart, "
    "buffered seam smoothness, the exact round-trip lowerTrack identities, compactifyStrip and one maximum over the "
    "original finite composition carrier; see blueprint/evidence/proof-reduction-3282/composition-preglue-review.md "
    "and composition-preglue-independent-review.md. The entire original construction record is archived. "
    "Every original supplier remains in the prerequisite closure, and all later estimates use this identical selected preglue. "
    "No fresh specialized Lean acceptance, residual estimate, frame, inverse, class or uniqueness consequence is claimed."
)
consumers = {n["id"]: {"evidence": evidence, "sourceChecks": checks}
             for n in data["nodes"] if ACTION in n["needs"]}
spec = {
    "schema": 1, "baseline": BASE,
    "baselineCounts": {"nodes": 652, "proved": 609, "open": 43, "conditional": 0},
    "targetCounts": {"nodes": 651, "proved": 609, "open": 42, "conditional": 0},
    "retirements": {ACTION: {
        "status": "open",
        "reason": "Exact construction deduction from the actual zero-H chord, accepted simultaneous boundary chart and generic literal chart splice; all moving-boundary regions and complete compactified faces are checked, and the original finite carrier supplies one threshold. Existing PR246 is credited but no pending compilation is used.",
        "suppliers": nodes[ACTION]["needs"],
        "review": "blueprint/evidence/proof-reduction-3282/composition-preglue-independent-review.md",
    }},
    "reviews": ["blueprint/evidence/proof-reduction-3282/" + name for name in (
        "composition-preglue-review.md", "composition-preglue-independent-review.md",
        "composition-preglue-source-bindings.json", "composition-prose-review.md")],
    "consumers": consumers,
    "preserve": sorted(set(nodes) - {ACTION}),
}
(D / "spec.json").write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"sourceDeclarations": len(checks), "consumers": list(consumers), "baseline": BASE}))
