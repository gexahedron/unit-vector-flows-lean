#!/usr/bin/env python3
"""Rehearse only the pinned builder's pure metadata gates in an isolated directory.

The input snapshot is assembled from immutable main f2f858f, whose entire
blueprint tree equals main78f, and the explicitly pending proposal. No active
repository, source-audit record, proof output, HTML or SVG is written here.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path

BUILDER_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
BUILDER_BLOB = "ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7"
INPUT_SHA = "bbc44413d7544369cb02a003347de8f89bb0b8b6bf43a2e86b5fbd80106b1789"
MAIN = "f2f858fc694796e90d930def19daf7d940044472"
TREE = "67d2b2298ee76814b34a9734eb3ca419bef1496b"
TARGET = "collar-coverage--disc-raw-full-convergence"
TARGET_SHA = "87af4ba5cdf8fcdc90a2ef081564058c37b37c3f42bca9cf3d328a260a3747b5"
PROOF = "84888d8627b02ae91f1af5a0d84dc7cb1fde85f4"
NEEDS = [
    "ordinary-low-dimensional-compactification--disc-face-buildings",
    "ordinary-low-dimensional-compactification--disc-gauge-clauses",
    "ordinary-low-dimensional-compactification--disc-vertex-map-clauses",
    "equation-convergence--punctured-level-clauses",
    "collar-coverage--disc-physical-jets",
    "face-pregluing--disc-coherent-finite-energy",
]
OWNED = [
    "Assembly", "Audit", "Configuration", "ContractAudit", "EnergyClass",
    "Faces", "NativeRecovery", "Paper", "PhysicalDiscJets", "SameMap",
]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    directory = args.input_dir.resolve()
    report = args.report.resolve()
    builder_path, input_path = directory / "build.py", directory / "inputs.json"
    assert not report.exists()
    raw = builder_path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == BUILDER_SHA
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == BUILDER_BLOB
    assert sha(input_path) == INPUT_SHA
    before_hashes = [sha(builder_path), sha(input_path)]
    data = json.loads(input_path.read_text())
    assert data["reviewed_main"] == MAIN and data["blueprint_tree"] == TREE
    spec = importlib.util.spec_from_file_location("ea06_reviewed_builder", builder_path)
    builder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(builder)
    current = data["current_record"]
    assert current == data["catalogue_record"]
    assert current["id"] == TARGET and current["status"] == "open"
    assert "conditionalOn" not in current and current["needs"] == NEEDS
    assert builder.reviewed_action_digest(current) == TARGET_SHA
    assert data["source_review"]["nodeSha256"] == TARGET_SHA
    draft = data["proposal"]
    assert draft["activation"] is False and draft["reviewed_main"] == MAIN
    assert draft["proposed_proof_commit"] == PROOF
    proposed = draft["proposed_after_acceptance"]
    assert proposed["status"] == "conditional" and proposed["needs"] == NEEDS
    changed = {key for key in set(current) | set(proposed)
               if current.get(key) != proposed.get(key)}
    assert changed == {"status", "files", "evidence", "conditionalOn"}
    assert proposed["files"] == current["files"] + [
        "JainFirst/Unconditional/DiscRawFullConvergence/" + name + ".lean"
        for name in OWNED
    ]
    conditions = proposed["conditionalOn"]
    assert [entry["node"] for entry in conditions] == NEEDS[-2:]
    assert "explicit unclosed input hclass/classAddition" in conditions[1]["hypothesis"]
    assert "finite energy alone does not supply it" in conditions[1]["hypothesis"]
    before = copy.deepcopy(data["projection"])
    after = copy.deepcopy(before)
    before_node = next(n for n in before["nodes"] if n["id"] == TARGET)
    after_node = next(n for n in after["nodes"] if n["id"] == TARGET)
    assert before_node["needs"] == NEEDS and before_node["status"] == "open"
    after_node["status"] = "conditional"
    after_node["conditionalOn"] = copy.deepcopy(conditions)
    builder.validate_action_inputs(before)
    builder.validate_action_inputs(after)
    assert builder.structure(before) == builder.structure(after) == data["frozen"]
    assert len(before["nodes"]) == len(after["nodes"]) == data["frozen_lock"]["nodes"] == 733
    edges = sum(len(n["needs"]) for n in before["nodes"])
    assert edges == data["frozen_lock"]["edges"] == 1875
    unchanged = 0
    for old, new in zip(before["nodes"], after["nodes"]):
        assert old["id"] == new["id"]
        if old["id"] != TARGET:
            assert old == new
            unchanged += 1
    assert unchanged == 732
    counts = lambda d: {key: sum(n["status"] == key for n in d["nodes"])
                        for key in ("proved", "open", "conditional")}
    assert counts(before) == {"proved": 611, "open": 112, "conditional": 10}
    assert counts(after) == {"proved": 611, "open": 111, "conditional": 11}
    assert before_hashes == [sha(builder_path), sha(input_path)]
    output = {
        "schema": "ea06-raw-disc-current-main-pending-metadata-rehearsal/v2",
        "result": "pure-schema-and-frozen-structure-rehearsal-passed",
        "activation": False,
        "reviewed_main": MAIN,
        "identical_blueprint_at": "78f47b754af8f87da39580352c33484ac6a20f7e",
        "blueprint_tree": TREE,
        "proposed_proof_commit": PROOF,
        "action": TARGET,
        "current_target_digest": TARGET_SHA,
        "proposed_target_digest": builder.reviewed_action_digest(proposed),
        "unchanged_builder_sha256": BUILDER_SHA,
        "unchanged_builder_git_blob": BUILDER_BLOB,
        "input_snapshot_sha256": INPUT_SHA,
        "builder_functions_executed": [
            "reviewed_action_digest", "validate_action_inputs", "structure"],
        "nodes": 733,
        "arrows": edges,
        "unchanged_other_projected_records": unchanged,
        "before_counts": counts(before),
        "hypothetical_after_counts": counts(after),
        "all_six_needs_retained": NEEDS,
        "exact_two_proposed_conditions": conditions,
        "original_statement_assumptions_and_selected_data_retained": True,
        "explicit_full_class_input_remains_unclosed": True,
        "frozen_files_required_unchanged": data["frozen_lock"]["files"],
        "full_builder_executed": False,
        "source_audit_promoted": False,
        "rendered_page_verified": False,
        "proof_artifacts_or_compiler_run": False,
        "mathematical_acceptance": False,
        "remaining_gates": draft["mandatory_before_activation"],
    }
    report.parent.mkdir(parents=True, exist_ok=True)
    report.write_text(json.dumps(output, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"result": output["result"], "report_sha256": sha(report),
                      "report_bytes": report.stat().st_size}))
if __name__ == "__main__":
    main()
