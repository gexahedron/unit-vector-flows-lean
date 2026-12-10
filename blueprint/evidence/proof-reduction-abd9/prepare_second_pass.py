#!/usr/bin/env python3
"""Specify four independently reviewed direct consequences; no graph writes."""

import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
BASELINE = "ae82658f0ab95d0c5e68f2b638720e9759d4b026"
data = json.loads((ROOT / "blueprint/milestones.json").read_text())
nodes = {node["id"]: node for node in data["nodes"]}
reasons = {
    "continuation-maps--zero-dimensional-compactness":
        "The retained bounded-energy extraction gives one strict subsequence; the unchanged index-zero exclusion makes that same limit unbroken, and the unchanged unbroken-convergence theorem supplies full-square uniform convergence to the original K strip of the same index and full ends. ContinuousMap.tendsto_iff_tendstoUniformly and the existing induced native topology read this as convergence in the original fibre. No extraction, end-control or index producer is removed.",
    "continuation-maps--finite-counts":
        "The accepted fixed-state index-zero isolation theorem applies to the same surjective Fredholm derivative retained by NativeRegularAt. The existing parameter-preserving zero-chart homeomorphism transfers isolation to the original native index-zero fibre. Its retained full sequential compactness rules out an infinite injective sequence, so the entire carrier is finite. No global chart, energy cutoff, replacement topology or new analytic adapter is needed.",
    "continuation-maps--breaking-native-continuity":
        "The unchanged equation-continuity contract already supplies the original physical tube readout continuous in the same local bounded-source trivializations; the unchanged coherent correction contract supplies continuity of the same transported zero. Compose them at every base neck, including the threshold in the relative-ray topology. Smooth recovery identifies the literal output with the original native map; no ordinary-family adapter is needed.",
    "continuation-maps--breaking-collar":
        "The retained local fullness, native continuity and injectivity give an open embedding of the original neck ray into the original index-one fibre. The finite carrier gives a common positive threshold. Existing faceCollarsOfOpenEmbedding and FaceCollars.isOpenEmbedding_closedCollar construct exactly the requested FaceCollars.Space and its own canonical endpoint extension. Identification with strip convergence and global compactness remain at their unchanged separate consumers.",
}

def unique(values):
    return list(dict.fromkeys(values))

def expand(key):
    if key not in reasons:
        return [key]
    return unique(leaf for dep in nodes[key]["needs"] for leaf in expand(dep))

before = {"nodes": len(nodes), **dict(Counter(n["status"] for n in nodes.values()))}
assert before == {"nodes": 762, "proved": 615, "open": 137, "conditional": 10}
assert all(nodes[key]["status"] == "open" for key in reasons)
assert not any(c["node"] in reasons for n in nodes.values() for c in n.get("conditionalOn", []))
patches = {}
for key, node in nodes.items():
    if key in reasons:
        continue
    needs = unique(leaf for dep in node["needs"] for leaf in expand(dep))
    if needs != node["needs"]:
        patches[key] = {
            "needs": needs,
            "evidence": node["evidence"] + " The independently reviewed second pass applies the same native compactness, regular-isolation, continuity and collar-assembly inputs directly; no surviving statement, selected witness or hypothesis is changed. See evidence/proof-reduction-abd9/second-pass-summary.md.",
        }

spec = {
    "schema": 1, "date": "2026-12-10", "baseline": BASELINE,
    "baselineCounts": before,
    "reviewedTargetCounts": {"nodes": 758, "proved": 615, "open": 133, "conditional": 10},
    "retireOpen": list(reasons), "retireProved": [], "promoteOpen": [],
    "promoteConditional": [], "addedOpen": [], "layoutAdjustments": {},
    "preserve": [
        "continuation-maps--fixed-index-energy",
        "continuation-maps--ordered-levels",
        "continuation-maps--index-zero-single-level",
        "continuation-maps--unbroken-limit-convergence",
        "continuation-analysis--native-local-zeros",
        "continuation-regularity",
        "continuation-maps--breaking-equation-continuity",
        "continuation-maps--breaking-coherent-corrections",
        "continuation-maps--breaking-smooth-recovery",
        "continuation-maps--breaking-injectivity",
        "continuation-maps--breaking-local-fullness",
        "continuation-maps--breaking-carrier-finite",
        "continuation-maps--breaking-coverage",
        "continuation-maps--one-dimensional-compactification",
        "continuation-maps--breaking-value-uniqueness",
        "continuation-homotopies--parameter-convergence-topology",
        "continuation-homotopies--parameter-limit-energy",
    ],
}
change = {
    "nodePatches": patches,
    "retirementReasons": reasons,
    "replacementNeeds": {key: list(nodes[key]["needs"]) for key in reasons},
    "reviewBasis": [
        "blueprint/evidence/proof-reduction-abd9/continuation-second-pass-review.md",
        "blueprint/evidence/proof-reduction-abd9/topology-second-pass-review.md",
        "blueprint/evidence/proof-reduction-abd9/second-pass-independent-review.md",
    ],
    "aliases": {key: expand(key) for key in reasons},
    "conditionalProducerRedirects": {},
}
for filename, content in [("second-pass-spec.json", spec), ("second-pass-patches.json", change)]:
    (HERE / filename).write_text(json.dumps(content, ensure_ascii=False, indent=2) + "\n")
print(json.dumps({"retirements": len(reasons), "affectedConsumers": len(patches), "before": before, "after": spec["reviewedTargetCounts"]}, indent=2))
