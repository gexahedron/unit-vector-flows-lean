#!/usr/bin/env python3
"""Reconstruct the reviewed nine-action specification after executor replacement.

The exact baseline and original contracts are read from Git. Application prose
is reconstructed from the independent reviews; it is rechecked before publication.
This script does not change mathematical statements, assumptions or statuses.
"""
import copy
import json
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[4]
D = pathlib.Path("blueprint/evidence/proof-reduction-7cbd")
BASE = "57721fb0fd8483fda57451baae12a994f5db7b20"
old = json.loads(subprocess.check_output(
    ["git", "show", BASE + ":blueprint/milestones.json"], cwd=ROOT))
nodes = {n["id"]: n for n in old["nodes"]}

retirements = {
    "continuation-maps--breaking-coherent-corrections": {
        "status": "open",
        "reason": "Apply the accepted heterogeneous finite-family Newton theorem and actual regional-zero continuity theorem to the literal original sources, equations, phase kernels and supplied sliced inverses. Keep the one selected family and every original unfinished supplier.",
        "suppliers": ["continuation-maps--breaking-preglue-error", "continuation-maps--breaking-nonlinear-remainder", "continuation-maps--breaking-sliced-inverse"],
        "review": "coherent-corrections-review.md"},
    "continuation-maps--breaking-phase-slice": {
        "status": "conditional",
        "reason": "Apply the accepted phase theorem to the same arbitrary supplied retained family; project its full original native/C1 certificate. Preserve its complete original conditional premise verbatim at equation continuity. No selector equality is inferred.",
        "suppliers": ["continuation-maps--breaking-equation-continuity"],
        "review": "phase-review.md"},
    "cylindrical-comparison": {
        "status": "open",
        "reason": "Apply the existing ChainRetract constructor to the identical supplied maps and three identities. The strict EdgeComparison attachment remains Open.",
        "suppliers": ["cylindrical-comparison--identify-end-complexes", "cylindrical-comparison--identify-triangular-complex"],
        "review": "chain-retract-review.md"},
    "cylindrical-comparison--identify-triangular-complex": {
        "status": "open",
        "reason": "Conjugate the same counted maps and homotopy through the already proved exact selected-member end-block equivalence, preserving all carriers, weights, rows and columns. Independent end identification remains Open.",
        "suppliers": ["continuation-homotopies", "cross-block-equation", "cylindrical-comparison--comparison-chain-maps", "end-blocks"],
        "review": "triangular-identification-review.md"},
    "face-pregluing--disc-coherent-corrections": {
        "status": "open",
        "reason": "Newton applies in the exact original measured local-S norms and physical kernels. An explicit invertible block operator supplies an auxiliary surjective normalization with the same kernel for the existing regional-zero continuity theorem; physical rank two is not assumed. The original normalized inverse stays Open.",
        "suppliers": ["face-pregluing--disc-centre-residual", "face-pregluing--disc-equation-continuity", "face-pregluing--disc-slice-inverse", "nonlinear-estimates"],
        "review": "disc-corrections-review.md"},
    "continuation-maps--unbroken-limit-convergence": {
        "status": "open",
        "reason": "The accepted fixed-datum near-chord and separated-path lemmas pin both whole tails to the original full chords. Central compact convergence gives the original uniform map topology on the same extraction subsequence. Full original class conservation and chain-index identity remain Open for the unchanged index.",
        "suppliers": ["continuation-maps--ordered-levels", "continuation-maps--level-chord-matching", "continuation-maps--level-class-conservation", "continuation-maps--chain-index-identity", "continuation-maps--central-level-chord-ends", "continuation-analysis--native-local-zeros", "continuation-analysis--end-jets"],
        "review": "unbroken-continuation-review.md"},
    "vertex-zero": {
        "status": "conditional",
        "reason": "Apply the accepted full native finite-count theorem to the same F.data aL, original finite fibres, inverse incident units and local automorphism. The exact curved-square premise remains Open and is inherited verbatim at target.",
        "suppliers": nodes["vertex-zero"]["needs"],
        "review": "vertex-second-review.md"},
    "continuation-analysis--identity-face-regularity": {
        "status": "conditional",
        "reason": "Apply the accepted actual derivative theorem to the identical local P already adopted at each original zero-neck centre. Preserve its existing section binding and complete native/relative-boundary attachment at parameter-sections. No positive-neck packet equality or global section is inferred.",
        "suppliers": nodes["continuation-analysis--identity-face-regularity"]["needs"],
        "review": "identity-second-review.md"},
    "continuation-analysis--parameter-universal-onto": {
        "status": "conditional",
        "reason": "At each positive-neck centre adopt once the literal retained reference/coefficient packet already required by the original conditional. Existing same-tuple theorems give all nine native blocks and actual total surjectivity from its exact same-section state-plus-neck Fredholm premise. Both complete original conditional clauses and their Open producers remain active.",
        "suppliers": nodes["continuation-analysis--parameter-universal-onto"]["needs"],
        "review": "universal-local-application-review.md"}
}
for r in retirements.values():
    r["review"] = str(D / r["review"])

def source(path, declaration, hypotheses):
    lines = (ROOT / path).read_text().splitlines()
    pattern = r"\b(?:theorem|lemma|def|structure)\s+" + re.escape(declaration) + r"(?![A-Za-z0-9_'.])"
    hits = [i for i, line in enumerate(lines, 1) if re.search(pattern, line)]
    assert len(hits) == 1, (path, declaration, hits)
    return {
        "path": path, "declaration": declaration, "line": hits[0],
        "materialHypotheses": hypotheses,
        "role": "accepted ingredient; exact mathematical application reviewed here, not a new Lean acceptance",
        "qualificationBoundary": "All original unresolved producers stay Open; the original selected objects, norms, operators and full conditional interfaces remain. No new application-wrapper compilation is claimed."}

checks = {
    "continuation-maps--breaking-coherent-corrections": [
        source("JainFirst/Unconditional/ContinuationCoherentCorrections/Finite.lean", "nonempty_finiteSliceCorrections", "The original finite tagged allowed carrier, heterogeneous sources and targets, same phase kernels and supplied sliced inverses, and original residual/remainder bounds."),
        source("JainFirst/Unconditional/ContinuationCoherentCorrections/OriginalContinuity.lean", "continuousAt_original_correction", "The same chosen zeros and complete original native/C1 gauge certificate, strict interior norm and actual original regional membership."),
        source("JainFirst/Unconditional/ContinuationCoherentCorrections/RegionalContinuity.lean", "continuousAt_gaugePulledSection_of_original_contract", "The full same-family certificate includes continuous equation-jet background and nonzero offset; continuity is at the actual corrected regional zero."),
        source("JainFirst/Unconditional/ContinuationCoherentCorrections/Finite.lean", "later_correction", "Increasing the threshold restricts the already selected family with literal equality of corrections.")],
    "continuation-maps--breaking-phase-slice": [
        source("JainFirst/Unconditional/ContinuationPhysicalPhase/PaperPhaseContract.lean", "paperPhaseContract", "The same arbitrary supplied T in each of the nine original problems, each stored member and both breaking signs; no new family is selected."),
        source("JainFirst/Unconditional/ContinuationPhysicalPhase/Readout.lean", "clockIndependentDisplacementReadout_of_base", "The original whole-fibre base readout law and the original compact readout equality, including nonzero states."),
        source("JainFirst/Unconditional/ContinuationCoherentCorrections/PhaseContinuity.lean", "originalNativeC0_of_originalC1", "The identical original family, source gauge, positive radius, base neighborhood, whole ball-to-region inclusion and native continuity.")],
    "cylindrical-comparison": [
        source("JainFirst/Pairwise/EdgeReplacement.lean", "ChainRetract", "The identical i,p,h and original three intertwining/homotopy identities; no square-zero premise."),
        source("JainFirst/Unconditional/CylindricalEndBlocks/Main.lean", "incoming_isolated_triangular_stageCounts", "The same supplied retained member, complete finite carriers, graph weights and explicit diagonal-unit equivalence; no member selection is repeated."),
        source("JainFirst/Unconditional/CylindricalEndBlocks/Main.lean", "stageCounts_differential_eq", "Original output-row/input-column convention of the actual weighted StageCounts; any orientation transpose is explicit.")],
    "cylindrical-comparison--identify-triangular-complex": [],
    "face-pregluing--disc-coherent-corrections": [
        source("JainFirst/StripGluingNewton.lean", "exists_unique_zero_in_slice", "The original measured Banach source, isometric target, normalized inverse and actual original source-ball residual/quadratic estimates."),
        source("JainFirst/Unconditional/TrineCoherentCorrections/Newton.lean", "continuousAt_symm_sliceZero", "Use the same physical kernel with auxiliary normalization ell composed with the original normalization. Its surjectivity follows from the explicit block inverse, not physical independence."),
        source("JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWMeasuredSourceBallRemainder.lean", "exists_actual_uniform_measured_quadratic_remainder_on_source_ball", "Exact W.trineMeasured row at the same local S, actual region and strict physical margin below W.radius."),
        source("JainFirst/Unconditional/DiscEquationContinuity/TrineData.lean", "exists_trineLocalCoefficientData", "Continuous original background/offset and compact coefficient range within the true physical domain."),
        source("JainFirst/Unconditional/DiscEquationContinuity/TrineLiteral.lean", "trineEquation_eq_banach", "The literal original full measured equation on its original region, including the actual selected zero."),
        source("JainFirst/Unconditional/DiscEquationContinuity/Readers.lean", "continuous_rawReader", "Continuity in the original moving source norm and physical coordinates."),
        source("JainFirst/Unconditional/DiscScaleFrames/SourceFamily.lean", "exists_sourceFamilyMap_local_bound", "Locally bounded inverse source gauges and isometric targets, after the fixed finite assignment of attaching points.")],
    "continuation-maps--unbroken-limit-convergence": [
        source("JainFirst/Unconditional/ContinuationChordMatching/Neck.lean", "eventually_slice_near_chord", "The same fixed original K, selected extraction and residual window mass; sole central centre at zero, no concentration points."),
        source("JainFirst/Unconditional/ContinuationChordMatching/Generic.lean", "eq_of_continuous_path_near", "Original continuous full-slice path, finite separated full-chord carrier and original individual endpoint limits; no common decay rate is assumed."),
        source("JainFirst/Unconditional/ContinuationChordMatching/Generic.lean", "exists_pos_separation_of_finite", "The entire finite complete-chord set at each original end."),
        source("JainFirst/Unconditional/ContinuationChordMatching/Paper.lean", "paperLevelsMatch", "The same retained central map and whole original subsequence; unchanged full class conservation and chain-index producers supply its original index.")],
    "vertex-zero": [
        source("JainFirst/Pairwise/NativeHeightFiniteVertex.lean", "nativeHeightFinite_count_eq_zero", "D=F.data aL with F.height, F.antipode and F.swap; full finite native IsolatedStrip carriers; same inverse incident coefficients and local automorphism. hSquare remains the exact original local curvature premise."),
        source("JainFirst/Pairwise/NativeHeightTrineBoundaryPotentials.lean", "selectedBoundaryPotentials_inverse_cancel", "The same F,aL, original incident circulation, native branes, common background and genuine determinant-Maslov indices; no family is selected again.")],
    "continuation-analysis--identity-face-regularity": [
        source("JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean", "retainedMovingSection_at_regularMember", "The already adopted local P at every original zero-neck centre p0.1=0, with full ordered chords, relative parameter, selected member, comparison members and weight."),
        source("JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean", "retainedMovingSection_at_regularMember_identity_regular", "The actual fderiv of that identical P.sectionMap; canonical radius restriction retains its weight and completion. Full completed native and relative-boundary realization remains Open.")],
    "continuation-analysis--parameter-universal-onto": [
        source("JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean", "exists_retained_coefficientPacket_native_and_conditionalOnto", "At each positive-neck centre retain one reference and its literal coefficient tuple once, with original graph/stage, complete chords, comparison members, relative pair and original weight. All nine native blocks use these same fields."),
        source("JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean", "section_onto_of_geometricFredholm", "Fredholmness is for the actual state-plus-real-neck fderiv of this exact P.sectionMap, holding the original relative pair fixed. The conclusion is surjectivity of its full derivative; both original attachments stay Open.")]
}
checks["cylindrical-comparison"].append(source("JainFirst/Unconditional/CylindricalEndBlocks/IsolatedBridge.lean", "selected_regular_endBlocks_isolated", "The exact original selected regular member and isolated native end-block carriers, full original chords and weights; no seed-only or independently selected substitute."))
checks["cylindrical-comparison--identify-triangular-complex"] = checks["cylindrical-comparison"][1:]

consumers = {}
for key, node in nodes.items():
    if key in retirements:
        continue
    replaced = [k for k in node["needs"] if k in retirements]
    if replaced:
        consumers[key] = {
            "evidence": "Exact deductions on the original supplied objects replace the retired applications: "
                        + ", ".join(replaced)
                        + ". Every original unproved supplier remains; no witness, weight, norm, full chord carrier or actual operator is replaced. See evidence/proof-reduction-7cbd/README.md and the archived complete original contracts.",
            "sourceChecks": [copy.deepcopy(c) for k in replaced for c in checks[k]]}

inherited = {k: nodes[k]["conditionalOn"] for k, r in retirements.items()
             if r["status"] == "conditional"}
destinations = {"vertex-zero": ["target"]}
for source_id, entries in inherited.items():
    for entry in entries:
        for target in destinations.get(source_id, [entry["node"]]):
            consumer = consumers.setdefault(target, {"evidence": "", "sourceChecks": []})
            consumer["evidence"] += " The complete original conditional interface from " + source_id + " remains binding here. "
            consumer["sourceChecks"] += copy.deepcopy(checks[source_id])

consumers["continuation-maps--breaking-equation-continuity"]["evidence"] += (
    "Retain the original same-family PaperRetainedIsContinuous certificate, including whole-fibre readout, "
    "the full HasLocalGaugeNativeC1 certificate, background and nonzero offset, original weighted source gauges, "
    "positive fixed-source radius, base neighborhood, ball-to-region inclusion and native compactified-map continuity.")
consumers["target"]["evidence"] += (
    "Apply nativeHeightFinite_count_eq_zero on the retained S=F.data aL with its full native fibres and inverse "
    "incident units. Its unchanged hSquare comes only from the still-Open local height curvature identity for "
    "that same matrix and selectedBoundaryPotentials_inverse_cancel for the same F,aL and circulation. "
    "The selected local automorphism gives inverse-unit covariance. The strict original EdgeComparison stays required.")
consumers["continuation-analysis--parameter-sections"]["evidence"] += (
    "For the required cylindrical local charts centered at p0.1=0, retain P := retainedMovingSection_at_regularMember "
    "at each supplied original native centre, complete chord pair and relative parameter, with the original selected "
    "member, comparison members and weight. This is the exact local packet already adopted by the original identity "
    "application; all nine native blocks and its actual derivative concern this identical P.sectionMap. "
    "At a positive-neck centre retain once the literal RetainedMovingCoefficientPacket.sectionMap already prescribed "
    "by the original universal conditional, with C=P.reference, G=P.principal and F=P.zeroth. Existing "
    "moving_section_realizes, moving_section_jointAtCenter, moving_stateDerivative_native, moving_coefficient_freeze "
    "and the original core-zero/weak-equation theorems give all nine blocks for those same fields. A positive-centred "
    "chart may be restricted to positive necks. Full completed native and relative-boundary atlas/zero-correspondence, "
    "including overlaps, remains Open for these local packets. No global section, continuous chart-selector choice "
    "or equality between independently selected positive-neck packets is inferred.")
consumers["continuation-analysis--parameter-fredholm"]["evidence"] += (
    "At each positive-neck centre use the same locally adopted RetainedMovingCoefficientPacket.sectionMap as parameter-sections. Its actual "
    "state-plus-real-neck fderiv, with the original relative pair fixed, is precisely hGeo in "
    "section_onto_of_geometricFredholm. Identifying and proving Fredholmness of this actual operator stays Open "
    "on the original weight, tracks and completion; no comparison operator or independent chart replaces it.")
for key in consumers:
    if "continuation-analysis--parameter-universal-onto" in nodes[key]["needs"]:
        consumers[key]["evidence"] += (
            "The original zero-centred identity packet and positive-centred retained coefficient packet are "
            "used only in their respective local chart roles. Surjectivity applies to the actual derivative "
            "of each same local section; its full native atlas and same-section geometric Fredholm work remain Open.")

reviews = list(dict.fromkeys(r["review"] for r in retirements.values()))
reviews += [str(D / n) for n in [
    "independent-math-review.md", "universal-independent-review.md",
    "vertex-second-review.md", "identity-second-review.md"]]
spec = {
    "schema": 1, "baseline": BASE,
    "baselineCounts": {"nodes": 688, "proved": 605, "open": 79, "conditional": 4},
    "targetCounts": {"nodes": 679, "proved": 605, "open": 74, "conditional": 0},
    "retirements": retirements, "reviews": list(dict.fromkeys(reviews)), "consumers": consumers,
    "inheritedPremises": inherited, "inheritedPremiseTargets": destinations,
    "preserve": [
        "target", "joint--edge-comparison", "cylindrical-comparison--identify-end-complexes",
        "cylindrical-comparison--comparison-chain-maps", "continuation-homotopies",
        "continuation-maps--one-dimensional-compactification", "face-pregluing--disc-slice-inverse",
        "continuation-maps--breaking-equation-continuity", "continuation-maps--breaking-sliced-inverse",
        "continuation-maps--breaking-recovered-index-one", "continuation-maps--level-class-conservation",
        "continuation-maps--chain-index-identity", "continuation-homotopies--parameter-level-chord-matching",
        "continuation-homotopies--parameter-unbroken-convergence", "continuation-homotopies--composition-closeness",
        "pair-square--local-height-curvature", "continuation-analysis--parameter-sections",
        "continuation-analysis--parameter-fredholm"]}
assert len(consumers) == 17
assert sum(map(len, inherited.values())) == 5
(ROOT / D / "spec.json").write_text(json.dumps(spec, ensure_ascii=False, indent=2) + "\n")
print("Reconstructed nine retirements, 17 changed consumers, five verbatim inherited clauses.")
