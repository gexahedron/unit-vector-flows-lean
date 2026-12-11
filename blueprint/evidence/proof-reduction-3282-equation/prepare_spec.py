#!/usr/bin/env python3
"""Bind the reviewed equation-passage deduction to its published integration parent."""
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
ACTION = "continuation-homotopies--parameter-equation-passage"
data = json.loads(subprocess.check_output(["git", "show", BASE + ":blueprint/milestones.json"], cwd=ROOT))
nodes = {n["id"]: n for n in data["nodes"]}
binding = json.loads((D / "equation-passage-source-bindings.json").read_text())
assert nodes[ACTION] == binding["originalAction"]
assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip() == BASE
for review_name in ("equation-passage-source-bindings.json", "equation-passage-independent-review.json"):
    review = json.loads((D / review_name).read_text())
    for source in review["sources"]:
        raw = (ROOT / source["path"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == source["sha256"], source["path"]
        assert raw == subprocess.check_output(["git", "show", BASE + ":" + source["path"]], cwd=ROOT)

requirements = {
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/SelectedGradient.lean": ["retained_homotopy_small_energy"],
    "JainFirst/Unconditional/ContinuationEndWindowPassage/CompactValues.lean": ["exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedSmoothFamily.lean": ["affineSmoothFamily", "affineSmoothFamily_data", "translatedMovingSmoothFamily", "translatedMovingSmoothFamily_data"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedParameters.lean": ["translatedData_left_affineMember", "translatedData_right_affineMember"],
    "JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean": ["translatedData_exact_middle", "translatedData_exact_tails"],
    "JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean": ["lowerTrack_left", "lowerTrack_right", "lowerTrack_middle"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedTracks.lean": ["translatedClockExtended_smooth", "affineClockExtended_smooth", "planarGaugeMotion_lower_image"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/RawGraph.lean": ["parameterStraightenedGraph_equation", "parameterStraightenedGraph_recover", "parameterStraightenedGraph_lower", "parameterStraightenedGraph_upper"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/GaugeFamily.lean": ["parameterGauge_jointSmooth", "parameterGauge_inverse_jointSmooth", "parameterGaugedStructure_horizontal", "parameterGaugedStructure_vertical_tame", "gaugedGraphFamily"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/CompactFamilyStructure.lean": ["frozenFamilyStructure", "frozenFamilyLift_holomorphic", "frozenFamilyStructure_tame_at"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/FamilyReadback.lean": ["parameterGraphCarrier_isCompact", "parameterAmbientReadback_smooth"],
    "JainFirst/Unconditional/ContinuationHomotopySmallEnergy/UniformTame.lean": ["exists_uniform_graph_taming"],
    "JainFirst/Unconditional/ContinuationCentralSmallEnergy/AmbientGraphReadback.lean": ["exists_uniform_embedding_readback_derivative"],
    "JainFirst/Unconditional/ContinuationCentralSmallEnergy/GraphProductLabels.lean": ["graphProductLabel_isLagrangian"],
    "JainFirst/Unconditional/ContinuationCentralEquationPassage/OpenGraphWindow.lean": ["open_graph_window_smooth_readback"],
    "JainFirst/Unconditional/ContinuationCentralEquationPassage/RealJets.lean": ["real_strip_jets_of_complex"],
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
            "role": "Exact source ingredient in the independently reviewed homotopy equation-passage deduction",
            "materialHypotheses": "Original selected relative family, actual shifted data and both moving-boundary slices, complete endpoints, compact confinement and the original concentration set. The shared threshold is fixed initially at half the small-energy mass threshold. Exhaustive exact local family readings use one frozen real parameter and the bounded offset in the source graph. The generic open-graph theorem uses the actual product labels with real auxiliary factor at both edges and the smooth forward physical readout. Full hypotheses and all-subsequence convergence are checked in equation-passage-review.md and its independent review. Global extraction, end attachment, energy, class and index are not inferred.",
        })

evidence = (
    "The equation and all physical chart derivatives pass to limits by the original small-energy estimate, "
    "generic punctured-source value extraction, and the accepted fixed frozen-parameter graph regularity theorem. "
    "Fix the common concentration threshold initially at half the mass threshold; retain the same family, shifts, "
    "finite concentration set and both actual boundary tracks. The real auxiliary factor has the real axis at both "
    "boundaries, bounded offsets stay in the source graph, and the forward gauge returns the physical maps. "
    "The exact finite/infinite shifted-data cases and the failure-subsequence argument supply every locally "
    "uniform limit and all original chart derivatives. See blueprint/evidence/proof-reduction-3282-equation/" 
    "equation-passage-review.md and equation-passage-independent-review.md. All four original prerequisites "
    "remain in the consumer closure. Ordered extraction, complete end attachment, energy, class, index and "
    "global convergence remain separate original obligations; no freshly compiled varying-family wrapper is claimed."
)
consumers = {n["id"]: {"evidence": evidence, "sourceChecks": checks}
             for n in data["nodes"] if ACTION in n["needs"]}
spec = {
    "schema": 1, "baseline": BASE,
    "baselineCounts": {"nodes": 651, "proved": 609, "open": 42, "conditional": 0},
    "targetCounts": {"nodes": 650, "proved": 609, "open": 41, "conditional": 0},
    "retirements": {ACTION: {
        "status": "open",
        "reason": "Full original closed-strip equation-and-all-jets passage is a deduction from the existing uniform small-energy, generic value extraction and fixed frozen-parameter graph theorems; all initial-threshold, exact shifted-family, both-boundary and every-limit applications are supplied without adding an independent analytic producer.",
        "suppliers": nodes[ACTION]["needs"],
        "review": "blueprint/evidence/proof-reduction-3282-equation/equation-passage-independent-review.md",
    }},
    "reviews": ["blueprint/evidence/proof-reduction-3282-equation/" + name for name in (
        "equation-passage-review.md", "equation-passage-independent-review.md",
        "equation-passage-source-bindings.json", "equation-passage-independent-review.json")],
    "consumers": consumers,
    "preserve": sorted(set(nodes) - {ACTION}),
}
(D / "spec.json").write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"sourceDeclarations": len(checks), "consumers": list(consumers), "baseline": BASE}))
