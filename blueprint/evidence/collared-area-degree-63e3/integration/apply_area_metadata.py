#!/usr/bin/env python3
"""Apply the independently accepted area action to a fresh isolated checkout.

This is a mechanical integration helper, not a proof or acceptance gate.
It requires the final evidence text and final mathematical review document.
The caller must first accept the original artifact and original contract.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
import subprocess
from collections import Counter
from pathlib import Path

AREA = "cylindrical-continuation-energy--equal-end-area-degree"
INDEX = "cylindrical-comparison--actual-index-attachment"
EVIDENCE = "blueprint/evidence/collared-area-degree-63e3"


def read(path):
    return json.loads(path.read_text())


def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def import_file(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--candidate", required=True, type=Path)
    parser.add_argument("--evidence-text", required=True, type=Path)
    parser.add_argument("--mathematical-review", required=True, type=Path)
    parser.add_argument("--artifact-review", required=True, type=Path)
    parser.add_argument("--redirect-helper", required=True, type=Path)
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    repo = args.repo.resolve()
    bp = repo / "blueprint"
    candidate = read(args.candidate)
    review = read(args.artifact_review)
    assert review["status"] == "byte-receipt-transcript-consistency-passed"
    assert args.mathematical_review.is_file()
    assert args.mathematical_review.stat().st_size > 100
    owned_prefix = "JainFirst/Unconditional/ContinuationCollaredAreaDegree/"
    owned_sources = {name: digest for name, digest in candidate["sourceSha256"].items()
                     if name.startswith(owned_prefix) and name.endswith(".lean")}
    assert len(owned_sources) == 9
    assert {name: digest for name, digest in review["source_sha256"].items()
            if name.startswith(owned_prefix) and name.endswith(".lean")} == owned_sources
    fixed_evidence = {
        "final-review.md": sha(args.mathematical_review),
        "independent-review.json": sha(args.artifact_review),
        "source-review.md": candidate["basis"]["source_review_sha256"],
        "original-action.json": candidate["basis"]["original_action_sha256"],
    }
    for name, digest in fixed_evidence.items():
        assert sha(repo / EVIDENCE / name) == digest, "Published review binding mismatch: " + name
    evidence_text = args.evidence_text.read_text().strip()
    assert evidence_text and "CANDIDATE ONLY" not in evidence_text
    builder = import_file("area_blueprint_build", bp / "build.py")
    redirector = import_file("area_edge_redirect", args.redirect_helper)
    live = read(bp / "milestones.json")
    catalogue = read(bp / "atomic/catalogue.json")
    audit = read(bp / "evidence/complete-source-audit.json")
    layout = read(bp / "frozen_layout.json")
    lock = read(bp / "frozen.lock.json")
    originals = {node["id"]: copy.deepcopy(node) for node in live["nodes"]}
    cat_nodes = {node["id"]: node for node in catalogue["nodes"]}
    for key in (AREA, INDEX):
        assert originals[key] == candidate["baselineNodes"][key], key + " changed since independent metadata review"
        assert cat_nodes[key] == originals[key]
    for path, digest in candidate["sourceSha256"].items():
        assert sha(repo / path) == digest, "Reviewed source changed: " + path
    for name, digest in lock["files"].items():
        assert sha(bp / name) == digest, "Pre-existing frozen lock mismatch: " + name
    assert builder.structure(live) == read(bp / "frozen.json")
    replacements = copy.deepcopy(candidate["proposedNodes"])
    replacements[AREA]["evidence"] = evidence_text
    assert replacements[AREA]["statement"] == originals[AREA]["statement"]
    assert replacements[AREA]["assumptions"] == originals[AREA]["assumptions"]
    assert {k: v for k, v in replacements[INDEX].items() if k != "needs"} == {
        k: v for k, v in originals[INDEX].items() if k != "needs"}
    for container in (live, catalogue):
        for i, node in enumerate(container["nodes"]):
            if node["id"] in replacements:
                container["nodes"][i] = copy.deepcopy(replacements[node["id"]])
    for key in (AREA, INDEX):
        updated = copy.deepcopy(candidate["activeContracts"][key])
        updated["nodeSha256"] = builder.reviewed_action_digest(replacements[key])
        updated["reviewBasis"].append("collared-area-degree-63e3/final-review.md")
        audit["activeContracts"][key] = updated
    audit["sourceSha256"].update(candidate["sourceSha256"])
    audit["activeNodeCount"] = len(live["nodes"])
    audit["activeEdgeCount"] = sum(len(n["needs"]) for n in live["nodes"])
    audit["statusCounts"] = dict(Counter(n["status"] for n in live["nodes"]))
    audit["actualCollaredAreaDegree63e3"] = {
        "action": AREA,
        "status": "conditional",
        "originalAction": "collared-area-degree-63e3/original-action.json",
        "finalReview": "collared-area-degree-63e3/final-review.md",
        "originalArtifactReview": "collared-area-degree-63e3/independent-review.json",
        "sourceReviewSha256": candidate["basis"]["source_review_sha256"],
        "inheritedCondition": replacements[AREA]["conditionalOn"],
        "dependencyChange": {
            "removed": [redirector.SOURCE, AREA],
            "added": [redirector.SOURCE, INDEX],
            "reason": "The area proof directly uses the lower and upper physical integration/degree calibrations. The collared Maslov construction supplies the genuine geometric section and class target of the still-open actual-index attachment.",
        },
        "paperChange": "None required by independent original-contract review.",
    }
    geometry = redirector.redirect(layout)
    expected_edges = {d + "->" + n["id"] for n in live["nodes"] for d in n["needs"]}
    actual_edges = {redirector.title(n) for n in redirector.walk(layout)
                    if n.get("attributes", {}).get("class") == "edge"}
    assert actual_edges == expected_edges
    builder.validate_action_inputs(live)
    changed = {n["id"] for n in live["nodes"] if n != originals[n["id"]]}
    assert changed == {AREA, INDEX}
    before_path = repo / EVIDENCE / "metadata-before.json"
    assert not before_path.exists(), "Preserve the previous integration attempt before retrying"
    baseline = {
        "base_commit": subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip(),
        "nodes": {k: originals[k] for k in (AREA, INDEX)},
        "frozen_lock": read(bp / "frozen.lock.json"),
        "sourceAuditCandidateSha256": sha(args.candidate),
        "mathematicalReviewSha256": sha(args.mathematical_review),
        "artifactReviewSha256": sha(args.artifact_review),
    }
    report = {"applied": args.apply, "changed_nodes": sorted(changed),
              "nodes": len(live["nodes"]), "edges": len(expected_edges),
              "nodes_preserved_in_layout": geometry["nodes_preserved"],
              "unchanged_edge_geometries": geometry["edges_preserved"],
              "removed_edge": geometry["removed"], "added_edge": geometry["added"]}
    if args.apply:
        write(before_path, baseline)
        write(bp / "milestones.json", live)
        write(bp / "atomic/catalogue.json", catalogue)
        write(bp / "evidence/complete-source-audit.json", audit)
        write(bp / "frozen.json", builder.structure(live))
        write(bp / "frozen_layout.json", layout)
        lock["nodes"] = len(live["nodes"])
        lock["edges"] = len(expected_edges)
        lock["reason"] += " After independent acceptance of the actual collared area-degree action, its direct physical integration proof removes the collared-Maslov prerequisite from that action. The genuine geometric Maslov prerequisite is attached to the existing actual-index action, whose statement, Open status and remaining analytic hypotheses are retained. All frozen node positions and every surviving edge geometry are preserved."
        for name in lock["files"]:
            lock["files"][name] = sha(bp / name)
        write(bp / "frozen.lock.json", lock)
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
