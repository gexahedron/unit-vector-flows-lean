#!/usr/bin/env python3
"""Reconcile the reviewed reductions with current main; no graph writes."""

import copy
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
BASELINE = "5c3528b622ac7e5f90ead99da35d07193e9c66cb"
DATA = json.loads((ROOT / "blueprint/milestones.json").read_text())
NODES = {node["id"]: node for node in DATA["nodes"]}

REASONS = {
    "collar-coverage--disc-recovery-smoothing":
        "The existing uniform physical fibre and measured value bounds turn the same coherent correction estimate and centre residual into uniform closeness of the literal compactified maps. Native membership, actual smoothness, equation and energy remain supplied by their original inputs.",
    "collar-coverage--disc-native-continuity":
        "DiscScaleFrameFamily.map_continuous reads the retained coherent correction's continuity under the exact original local source identifications into continuity of the same compactified maps at all positive scales.",
    "collar-coverage--disc-class-addition":
        "The accepted ordinary and trine class-neighbourhood theorems apply directly to those same smoothings, with one positive tolerance at all sufficiently small scales. Finite minima over the fixed face carrier retain the original node assignment and classes.",
    "collar-coverage--disc-collar":
        "Continuity, injectivity and the retained local-openness conclusion make the very same scale map an open embedding; its homeomorphism onto its literal image is precisely the punctured collar. Full convergence, coverage, Sobolev realization and the zero endpoint remain separate unchanged actions.",
    "face-pregluing--disc-corrections":
        "Floer.Strip.mk assembles the same literal measured map, full ends, original closed boundary labels, smooth recovery, original physical equation and finite energy. The compactified side extension is the existing closed-set/dense-range argument; no state or analytic producer is selected again.",
    "pair-square":
        "Substitute the checked cancellation of the two complete original ordinary boundary potentials into the still-Open same-matrix curved identity. This produces the exact finite endpoint hSquare without another geometric obligation.",
    "pair-square--local-height-zero":
        "Substitute selectedBoundaryPotentials_inverse_cancel into the still-Open same-height curved identity. The compatible inverse circulation weights and all original potential inputs remain. vertex-zero keeps its literal hSquare hypothesis and conditional status.",
    "vertex-model":
        "Apply the accepted nativeHeightFiniteMatrix_eq_zero to the same selected symmetric datum and complete carriers. The actual generic-field involution has the required inverse-unit covariance by Units.ext, three Fin 3 cases and map_inv. Same-matrix square zero remains conditional on its original geometric producer.",
    "joint--base-zero":
        "The accepted nativeBaseCounts_matrixOver_zero applies to the original empty-stage Hamiltonian and complex structure and the same local zero matrices. The already compiled canonicalStageCounts/nativeBaseCounts identification is literal; any enumeration-instance difference is proof-irrelevant Fintype transport.",
    "continuation-homotopies--parameter-boundary-parity":
        "Apply the accepted generic characteristic-two weighted-boundary theorem at the existing weighted-boundary consumer, retaining its actual compact one-manifold, class identities, interior constancy and eventual boundary weights. No new continuous-weight or boundary-enumeration producer is asserted.",
    "continuation-homotopies--negative-bubble-remainder":
        "The retained actual remainder has negative index, while the retained regularity of exactly that fixed-K state or H state-plus-parameter operator gives nonnegative index by regular_index_nonneg. Retain all three original inputs and their extraction/index attachments.",
    "continuation-analysis--parameter-index":
        "The accepted moving and compact geometricDerivative_index theorems give original state index plus one with the perturbation fixed, including redundant parameter columns. Original H-section/Fredholm and actual Maslov-index attachments stay Open, with no autonomous-translation subtraction.",
    "continuation-homotopies--composition-total-energy":
        "Use the independently required general parameter energy-conservation theorem. From every subsequence of the original glued composition, compactness/classification extracts only the two canonical-window components; existing map convergence identifies them with the prescribed pair. The subsequence criterion gives the same full energy limit, with no separate neck estimate and no cyclic dependency.",
    "continuation-homotopies--parameter-compactification":
        "The original metrizable topology and classified extraction already make every native sequence convergent along a subsequence; the added actual broken carrier is finite. compactSpace_iff_seqCompactSpace gives compactness of that same carrier. H-limit uniqueness stays Open in the original topology action, and boundary charts/density stay with the original downstream collars.",
}

def unique(values):
    return list(dict.fromkeys(values))


already_retired = sorted(set(REASONS) - NODES.keys())
REASONS = {key: value for key, value in REASONS.items() if key in NODES}

# Keep every original prerequisite. Additional cited inputs are also already
# in the original dependency closure; list them explicitly for the readouts.
replacement = {key: list(NODES[key]["needs"]) for key in REASONS}
replacement["collar-coverage--disc-recovery-smoothing"] = unique(
    replacement["collar-coverage--disc-recovery-smoothing"] + [
        "face-pregluing--disc-centre-residual",
        "nonlinear-estimates--disc-uniform-frames",
    ])
replacement["face-pregluing--disc-corrections"] = unique(
    replacement["face-pregluing--disc-corrections"] + [
        "nonlinear-estimates--disc-face-sections",
    ])
continuation = json.loads((HERE / "continuation-reduction-candidates.json").read_text())
for candidate in continuation["retirements"]:
    key = candidate["id"]
    if key in replacement:
        replacement[key] = unique(replacement[key] + candidate["replacementNeeds"])


def expand(key, stack=()):
    if key in stack:
        raise ValueError(f"Cycle in reviewed replacements: {key}")
    if key not in replacement:
        return [key]
    return unique(leaf for dep in replacement[key] for leaf in expand(dep, stack + (key,)))


node_patches = {}
for key, node in NODES.items():
    if key in REASONS:
        continue
    needs = unique(leaf for dep in node["needs"] for leaf in expand(dep))
    if needs != node["needs"]:
        node_patches[key] = {
            "needs": needs,
            "evidence": node["evidence"] +
                " The reviewed proof reduction uses the unchanged upstream statements directly for duplicate consequences; no statement, hypothesis, selected witness or status is strengthened. See evidence/proof-reduction-abd9/README.md and the source-specific independent review.",
        }

counts = {"nodes": len(NODES), **dict(Counter(n["status"] for n in NODES.values()))}
assert counts == {"nodes": 771, "proved": 615, "open": 146, "conditional": 10}
assert len(REASONS) == 9 and len(already_retired) == 5
assert all(NODES[key]["status"] == "open" for key in REASONS)
spec = {
    "schema": 1,
    "date": "2026-12-10",
    "baseline": BASELINE,
    "baselineCounts": counts,
    "reviewedTargetCounts": {"nodes": 762, "proved": 615, "open": 137, "conditional": 10},
    "previousReviewBaseline": "b8a70fa9593ce6608692b0c32701b776537c02a9",
    "alreadyRetiredByConcurrentMain": already_retired,
    "retireOpen": list(REASONS),
    "retireProved": [],
    "promoteOpen": [],
    "promoteConditional": [],
    "addedOpen": [],
    "layoutAdjustments": {
        "collar-coverage--disc-physical-jets": {
            "dx": 0,
            "dy": 97.64,
            "reason": "After retiring the native-strip and smoothing assemblies, the retained finite-energy prerequisite becomes direct. Its node occupied the same frozen row as this result. Move only this result to the next existing row, retaining its x coordinate and all panel bounds; do not remove the mathematical prerequisite."
        }
    },
    "preserve": [
        "collar-coverage--disc-nonstationarity",
        "collar-coverage--disc-collar-parameter-limit",
        "collar-coverage--disc-collar-full-convergence",
        "collar-coverage--disc-coverage",
        "collar-coverage--disc-injectivity",
        "collar-coverage--disc-local-fullness",
        "face-pregluing--disc-coherent-corrections",
        "face-pregluing--disc-coherent-smooth-recovery",
        "face-pregluing--disc-coherent-physical-equation",
        "face-pregluing--disc-coherent-finite-energy",
        "pair-square--curved-identity",
        "pair-square--local-height-curvature",
        "vertex-zero",
        "continuation-maps--breaking-value-uniqueness",
        "continuation-analysis--parameter-sections",
        "continuation-analysis--parameter-fredholm",
        "continuation-analysis--parameter-regularity",
        "cylindrical-comparison--actual-index-attachment",
        "continuation-homotopies--bubble-negative-index",
        "continuation-homotopies--parameter-convergence-topology",
        "continuation-homotopies--parameter-limit-energy",
        "continuation-homotopies--end-breaking-total-energy",
        "continuation-homotopies--parameter-boundary-topology",
        "continuation-homotopies--weighted-boundary",
    ],
}
patches = {
    "nodePatches": node_patches,
    "retirementReasons": REASONS,
    "replacementNeeds": replacement,
    "reviewBasis": [
        "blueprint/evidence/proof-reduction-abd9/ordinary-class-vertex-review.md",
        "blueprint/evidence/proof-reduction-abd9/native-assembly-and-square-zero-review.md",
        "blueprint/evidence/proof-reduction-abd9/vertex-and-base-specialization-review.md",
        "blueprint/evidence/proof-reduction-abd9/continuation-reduction-review.md",
        "blueprint/evidence/proof-reduction-abd9/continuation-compactification-review.md",
        "blueprint/evidence/proof-reduction-abd9/independent-class-collar-review.md",
        "blueprint/evidence/proof-reduction-abd9/external-reuse.md",
    ],
    "conditionalProducerRedirects": {},
    "aliases": {key: expand(key) for key in REASONS},
}
for filename, value in [("reduction-spec.json", spec), ("reduction-patches.json", patches)]:
    (HERE / filename).write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"retirements": len(REASONS), "survivingConsumersPatched": len(node_patches),
                  "before": counts, "after": spec["reviewedTargetCounts"]}, indent=2))
