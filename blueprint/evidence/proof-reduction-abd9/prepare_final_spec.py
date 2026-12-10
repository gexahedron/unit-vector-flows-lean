#!/usr/bin/env python3
"""Reconcile both reviewed passes with an exact current-main snapshot."""

import argparse
import ast
import copy
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--baseline", required=True)
args = parser.parse_args()
assert re.fullmatch(r"[0-9a-f]{40}", args.baseline)
data = json.loads((ROOT / "blueprint/milestones.json").read_text())
nodes = {node["id"]: node for node in data["nodes"]}

def literal_assignment(filename, variable):
    tree = ast.parse((HERE / filename).read_text())
    assignments = [node.value for node in tree.body if isinstance(node, ast.Assign)
                   and any(isinstance(target, ast.Name) and target.id == variable for target in node.targets)]
    assert assignments
    return ast.literal_eval(assignments[0])

first = literal_assignment("prepare_spec.py", "REASONS")
second = literal_assignment("prepare_second_pass.py", "reasons")
second.update({
    "continuation-homotopies--homotopy-count-finiteness":
        "The original joint H native zero charts preserve the literal map, neck and relative parameter. At the one selected c*, the original state-plus-neck derivative is onto and has index minus one plus one, hence zero; the pinned isolation theorem applies to that same section. The retained single-level and full-square convergence conclusions give sequential compactness inside the whole original positive-neck index-minus-one carrier. The injective-sequence argument gives finiteness without a cutoff or a new H chart/topology producer.",
    "continuation-analysis--parameter-regularity":
        "Apply the accepted residual_isRegularParameterOn_of_fredholm to each original open joint chart domain with state-plus-neck as its state and the literal common relative space as its parameter. The seven unchanged inputs provide smoothness, Fredholmness, full surjectivity, countable separable chart coverage and identity-face regularity. dense_residual_forall gives one good set in the original common parameter space. Choose a single c* in its intersection with the preassigned positive-radius open ball, once for all downstream consumers. No global chart extension, uniform index bound, new H data or second parameter selection is introduced.",
})
already_retired = sorted(set(first) - nodes.keys())
assert already_retired == sorted([
    "continuation-analysis--parameter-index", "joint--base-zero", "pair-square",
    "pair-square--local-height-zero", "vertex-model"])
reasons = {key: value for key, value in (first | second).items() if key in nodes}
assert len(reasons) == 15
assert all(nodes[key]["status"] == "open" for key in reasons)

def unique(values):
    return list(dict.fromkeys(values))

replacement = {key: list(nodes[key]["needs"]) for key in reasons}
replacement["collar-coverage--disc-recovery-smoothing"] = unique(
    replacement["collar-coverage--disc-recovery-smoothing"] + [
        "face-pregluing--disc-centre-residual", "nonlinear-estimates--disc-uniform-frames"])
replacement["face-pregluing--disc-corrections"] = unique(
    replacement["face-pregluing--disc-corrections"] + ["nonlinear-estimates--disc-face-sections"])
for candidate in json.loads((HERE / "continuation-reduction-candidates.json").read_text())["retirements"]:
    if candidate["id"] in replacement:
        key = candidate["id"]
        replacement[key] = unique(replacement[key] + candidate["replacementNeeds"])

def expand(key, stack=()):
    assert key not in stack and key in nodes
    if key not in replacement:
        return [key]
    return unique(leaf for dep in replacement[key] for leaf in expand(dep, stack + (key,)))

node_patches = {}
redirects = {}
for key, node in nodes.items():
    if key in reasons:
        continue
    needs = unique(leaf for dep in node["needs"] for leaf in expand(dep))
    fields = {}
    if needs != node["needs"]:
        fields["needs"] = needs
        fields["evidence"] = node["evidence"] + " The two independently reviewed simplification passes apply unchanged same-data inputs directly; all surviving statements, selected witnesses and hypotheses are retained. See evidence/proof-reduction-abd9/final-summary.md for the exact implication and net accounting."
    conditions = copy.deepcopy(node.get("conditionalOn", []))
    for condition in conditions:
        old = condition["node"]
        if old in reasons:
            # Retain the pending local-fullness theorem's exact continuity
            # proposition; only the pointer to its reviewed producer changes.
            assert key == "continuation-maps--breaking-local-fullness"
            assert old == "continuation-maps--breaking-native-continuity"
            target = "continuation-maps--breaking-coherent-corrections"
            condition["node"] = target
            redirects.setdefault(key, {})[old] = target
            fields["conditionalOn"] = conditions
            fields["needs"] = unique(needs + [target])
    if fields:
        node_patches[key] = fields

before = {"nodes": len(nodes), **dict(Counter(n["status"] for n in nodes.values()))}
after = dict(before, nodes=before["nodes"] - len(reasons), open=before["open"] - len(reasons))
first_spec = json.loads((HERE / "reduction-spec.json").read_text())
second_preserve = [
    "continuation-maps--fixed-index-energy", "continuation-maps--ordered-levels",
    "continuation-maps--index-zero-single-level", "continuation-maps--unbroken-limit-convergence",
    "continuation-analysis--native-local-zeros", "continuation-regularity",
    "continuation-maps--breaking-equation-continuity", "continuation-maps--breaking-coherent-corrections",
    "continuation-maps--breaking-smooth-recovery", "continuation-maps--breaking-injectivity",
    "continuation-maps--breaking-local-fullness", "continuation-maps--breaking-carrier-finite",
    "continuation-maps--breaking-coverage", "continuation-maps--one-dimensional-compactification",
    "continuation-homotopies--index-minus-one-single-level",
    "continuation-homotopies--parameter-unbroken-convergence",
    "continuation-analysis--parameter-sections", "continuation-analysis--parameter-fredholm",
    "continuation-analysis--parameter-universal-onto", "continuation-analysis--parameter-chart-cover",
    "continuation-analysis--identity-face-regularity",
]
preserve = [key for key in unique(first_spec["preserve"] + second_preserve)
            if key in nodes and key not in reasons]
spec = {
    "schema": 1, "date": "2026-12-10", "baseline": args.baseline,
    "baselineCounts": before, "reviewedTargetCounts": after,
    "retireOpen": list(reasons), "retireProved": [], "promoteOpen": [],
    "promoteConditional": [], "addedOpen": [],
    "alreadyRetiredByConcurrentMain": already_retired,
    "layoutAdjustments": {
        **first_spec["layoutAdjustments"],
        "continuation-maps--breaking-carrier-finite": {
            "dx": 0, "dy": 691.92,
            "reason": "Retiring the compactness and finiteness assemblies makes the original index-zero exclusion and unbroken-convergence prerequisites direct. Move only this result to the first existing row below both, at its unchanged x coordinate and inside its original panel. Preserve both mathematical edges and every other node, panel and viewport. Independently reviewed in final-layout-review.json.",
        },
    },
    "preserve": preserve,
}
review = json.loads((HERE / "reduction-patches.json").read_text())["reviewBasis"]
review += [
    "blueprint/evidence/proof-reduction-abd9/continuation-second-pass-review.md",
    "blueprint/evidence/proof-reduction-abd9/topology-second-pass-review.md",
    "blueprint/evidence/proof-reduction-abd9/second-pass-independent-review.md",
    "blueprint/evidence/proof-reduction-abd9/homotopy-finiteness-second-pass-review.md",
    "blueprint/evidence/proof-reduction-abd9/parameter-selection-second-pass-review.md",
    "blueprint/evidence/proof-reduction-abd9/second-pass-selection-and-homotopy-independent-review.md",
]
patches = {
    "nodePatches": node_patches, "retirementReasons": reasons,
    "replacementNeeds": replacement, "reviewBasis": review,
    "conditionalProducerRedirects": redirects,
    "aliases": {key: expand(key) for key in reasons},
    "metaPatch": {
        "derivedWitnessBindings": {
            **data["meta"].get("derivedWitnessBindings", {}),
            "homotopyRelativeParameter": {
                "notation": "c*",
                "scope": "Choose once for the original graph instance and the complete retained collection of relative H comparison problems, before constructing any downstream homotopy consumer.",
                "construction": "Apply the accepted residual-selection theorem on every original positive-neck joint native chart, intersect the resulting countable collection of good-parameter sets in the one original common parameter space, and choose c* once in its intersection with the preassigned positive-radius open ball. Define H_tau = H_(tau,c*) with this identical value throughout. The inequality norm(c*) < r implies the same closed-ball allowance; neither the parameter nor the radius is reselected.",
                "originalProducer": "continuation-analysis--parameter-regularity",
                "inputs": replacement["continuation-analysis--parameter-regularity"],
                "reviewedAnalyticInputs": [
                    "continuation-analysis--parameter-data",
                    "continuation-analysis--parameter-sections",
                    "continuation-analysis--parameter-fredholm",
                    "continuation-analysis--universal-onto",
                    "continuation-analysis--parameter-universal-onto",
                    "continuation-analysis--parameter-chart-cover",
                    "continuation-analysis--identity-face-regularity",
                ],
                "review": "blueprint/evidence/proof-reduction-abd9/parameter-selection-second-pass-review.md",
                "singleChoiceRequired": True,
                "newHypothesis": False,
            },
        },
    },
}
for filename, content in [("final-spec.json", spec), ("final-patches.json", patches)]:
    (HERE / filename).write_text(json.dumps(content, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"retirements": len(reasons), "affectedConsumers": len(node_patches),
                  "before": before, "after": after, "conditionalProducerRedirects": redirects}, indent=2))
