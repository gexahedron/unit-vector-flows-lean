#!/usr/bin/env python3
"""Bind the full reviewed bubble-extraction deduction to its integration parent."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
D = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--baseline", required=True)
BASE = parser.parse_args().baseline
assert re.fullmatch(r"[0-9a-f]{40}", BASE)
ACTION = "continuation-homotopies--parameter-bubble-extraction"
data = json.loads(subprocess.check_output(["git", "show", BASE + ":blueprint/milestones.json"], cwd=ROOT))
nodes = {n["id"]: n for n in data["nodes"]}
binding = json.loads((D / "bubble-extraction-source-bindings.json").read_text())
review = json.loads((D / "bubble-extraction-independent-review.json").read_text())
assert review["verdict"] == "PASS_FULL_ORIGINAL_MATHEMATICAL_CONTRACT"
assert nodes[ACTION] == binding["originalAction"]
assert hashlib.sha256((D / "bubble-extraction-review.md").read_bytes()).hexdigest() == review["primaryReviewSha256"]
assert hashlib.sha256((D / "bubble-extraction-source-bindings.json").read_bytes()).hexdigest() == review["primarySourceBindingsSha256"]
assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip() == BASE
for source in binding["sources"]:
    raw = (ROOT / source["path"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == source["sha256"], source["path"]
    assert raw == subprocess.check_output(["git", "show", BASE + ":" + source["path"]], cwd=ROOT)

requirements = {
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedSmoothFamily.lean": ["affineSmoothFamily_data", "translatedMovingSmoothFamily_data"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedParameters.lean": ["translatedData_left_affineMember", "translatedData_right_affineMember"],
    "JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean": ["translatedData_exact_middle", "translatedData_exact_tails"],
    "JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean": ["lowerTrack_left", "lowerTrack_right", "lowerTrack_middle"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedTracks.lean": ["planarGaugeMotion_lower_image"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/RawGraph.lean": ["parameterStraightenedGraph_equation", "parameterStraightenedGraph_recover", "parameterStraightenedGraph_lower", "parameterStraightenedGraph_upper"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/GaugeFamily.lean": ["parameterGauge_jointSmooth", "parameterGauge_mfderiv_vertical", "parameterGaugedStructure_horizontal", "parameterGaugedStructure_vertical_tame"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/CompactFamilyStructure.lean": ["frozenFamilyStructure_apply", "frozenFamilyLift_holomorphic", "frozenFamilyLift_density", "frozenFamilyStructure_tame_at"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/FamilyReadback.lean": ["parameterGraphCarrier_isCompact", "parameterAmbientReadback_smooth", "exists_uniform_parameter_readback"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/UniformTame.lean": ["exists_uniform_graph_taming"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/FamilyEnergy.lean": ["exists_uniform_family_graph_density_le"],
    "JainFirst/Unconditional/ContinuationCentralSmallEnergy/GraphProductLabels.lean": ["graphProductLabel_isLagrangian"],
    "JainFirst/Unconditional/ContinuationCentralEquationPassage/GraphEmbedding.lean": ["source_graph_embedding_isometry", "source_graph_embedding_isImmersion"],
    "JainFirst/Unconditional/CrossBlock/Compactness/DensityBound.lean": ["exists_abs_eval₂_le_ambient_tangent_product_confined"],
    "JainFirst/StripCompactnessRescaling.lean": ["exists_normalized_strip_scales"],
    "JainFirst/Unconditional/ContinuationBubbles/RescalingCases.lean": ["exists_rescaled_graph_case"],
    "JainFirst/Unconditional/ContinuationBubbles/BoundaryNativeReadoutMass.lean": ["rescaled_signed_window_mass_le"],
    "JainFirst/Unconditional/ContinuationBubbles/InteriorMass.lean": ["rescaled_interior_mass_le"],
    "JainFirst/Unconditional/ContinuationBubbles/BoundaryFrozenGraph.lean": ["frozen_physical_equation_of_graph", "continuation_frozen_tame"],
    "JainFirst/Unconditional/ContinuationCentralSmallEnergy/NativeFibreArea.lean": ["planarGaugeMotion_preserves_native_form"],
    "JainFirst/Unconditional/CrossBlock/Compactness/SphereRemoval.lean": ["exists_holomorphicSphere_of_finite_area_plane_confined"],
    "JainFirst/Unconditional/CrossBlock/Compactness/HalfPlaneDisc.lean": ["exists_holomorphicDisc_of_finite_area_halfPlane_confined"],
    "JainFirst/Pairwise/CylindricalGraphBraneAttachment.lean": ["lowerBrane_support", "lowerBrane_isLagrangian", "lowerBrane_isProperMap", "upperBrane_isLagrangian", "upperBrane_isProperMap"],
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
            "role": "Exact source ingredient in the full original varying-homotopy sphere/disc extraction deduction",
            "materialHypotheses": "Original selected relative family, supplied shifted bounded-energy sequence, unchanged positive concentration threshold, original compact confinement and both actual boundary tracks. The same one-real-parameter graph, bounded source offsets and closed product labels supply the generic plane/lower/upper rescaling theorem. Derivative normalization proves physical nonconstancy because both auxiliary projections become constant. Local graph-density domination, generic Fatou and exact symplectic readout on the vertical limit give finite physical area; confined removal retains the actual frozen datum and physical sphere/disc. Full original-contract, null-edge and donor-acceptance checks are in the primary, independent and source-provenance reviews. No full tree, class, index or total-energy identity is inferred.",
        })

evidence = (
    "The original varying-H concentration extraction follows from the same fixed frozen-parameter graph "
    "and accepted generic rescaling/removal theorems. The original positive concentration threshold is "
    "unchanged. Bounded graph derivative controls the actual native density; the pinned generic concentration "
    "theorem yields blowup, and normalized plane/lower/upper graph extraction uses the literal original maps "
    "and scales. Both auxiliary projections are constant in the limit, making the normalized limit physically "
    "nonconstant. Uniform local graph-area domination and generic Fatou give finite graph area; the exact "
    "vertical symplectic readout gives finite physical area. Confined removal produces the original frozen "
    "sphere or disc with its actual lower/upper label. See blueprint/evidence/proof-reduction-3282-bubble/"
    "bubble-extraction-review.md, bubble-extraction-independent-review.md and source-provenance-review.md. "
    "All five original suppliers remain in this consumer's closure; the complete original extraction action "
    "is archived. Full tree construction, energy/class conservation, actual indices and bubble exclusion "
    "remain separate. No fresh specialized homotopy-wrapper compilation is claimed."
)
consumers = {n["id"]: {"evidence": evidence, "sourceChecks": checks}
             for n in data["nodes"] if ACTION in n["needs"]}
spec = {
    "schema": 1, "baseline": BASE,
    "baselineCounts": {"nodes": 650, "proved": 609, "open": 41, "conditional": 0},
    "targetCounts": {"nodes": 649, "proved": 609, "open": 40, "conditional": 0},
    "retirements": {ACTION: {
        "status": "open",
        "reason": "Full original varying-H concentration extraction is a deduction from existing fixed-graph rescaling, area and removal results; exact local family readings, both original boundary labels, physical nonconstancy and vertical finite-area readout discharge the complete application without a new independent analytic producer.",
        "suppliers": nodes[ACTION]["needs"],
        "review": "blueprint/evidence/proof-reduction-3282-bubble/bubble-extraction-independent-review.md",
    }},
    "reviews": ["blueprint/evidence/proof-reduction-3282-bubble/" + name for name in (
        "bubble-extraction-review.md", "bubble-extraction-independent-review.md",
        "bubble-extraction-source-bindings.json", "bubble-extraction-independent-review.json",
        "source-provenance-review.md", "source-provenance-review.json")],
    "consumers": consumers,
    "preserve": sorted(set(nodes) - {ACTION}),
}
(D / "spec.json").write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"sourceDeclarations": len(checks), "consumers": list(consumers), "baseline": BASE}))
