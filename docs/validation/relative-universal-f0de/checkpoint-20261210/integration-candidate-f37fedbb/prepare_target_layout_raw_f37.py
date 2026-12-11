"""Prepare an INACTIVE, target-only blueprint proposal from an immutable base.

This never changes the checkout, accepts compiler evidence, or promotes the live
graph. Final evidence/source-audit integration and an actual build remain gates.
This variant reads authenticated raw baseline files and a compact d855 replay
reference; it never fetches/imports Git objects or reads full old layout trees.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
import subprocess
from collections import Counter
from pathlib import Path

ROOT = Path("/tmp/relative-universal-f0de/integration-4dd-0ef/repo")
LANE = ROOT / ".lean-ci/relative-universal-f0de"
TARGET = "continuation-analysis--parameter-universal-onto"
FREDHOLM = "continuation-analysis--parameter-fredholm"
DATA = "continuation-analysis--parameter-data"
SECTIONS = "continuation-analysis--parameter-sections"
EDGE = FREDHOLM + "->" + TARGET


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def git(*args):
    environment = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
    return subprocess.check_output(["git", *args], cwd=ROOT, env=environment)


def groups(layout):
    nodes, edges = {}, {}

    def walk(element):
        kind = element.get("attributes", {}).get("class")
        if kind in {"node", "edge"}:
            title = next(c.get("text") for c in element.get("children", [])
                         if c["tag"].split("}")[-1] == "title")
            destination = nodes if kind == "node" else edges
            assert title not in destination
            destination[title] = element
        for child in element.get("children", []):
            walk(child)

    walk(layout)
    return nodes, edges


def strip_groups(layout):
    result = copy.deepcopy(layout)

    def walk(element):
        element["children"] = [c for c in element.get("children", [])
                               if c.get("attributes", {}).get("class") not in {"node", "edge"}]
        for child in element["children"]:
            walk(child)

    walk(result)
    return result


def main():
    if not __debug__:
        raise SystemExit("This preparer requires assertions; Python -O is forbidden")
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    auth = json.loads((args.output / "authenticated-baseline.json").read_text())
    base = args.base
    assert base == auth["commit"]["sha"] == "f37fedbbbe9adba7ea94f8600dd733dfc5bef659"
    assert auth["commit"]["tree"]["sha"] == auth["root_tree"]["sha"] == (
        "d7241a460092d2e2b909d8765445d40e0b693060")
    assert auth["root_tree"]["truncated"] is False and auth["blueprint_tree"]["truncated"] is False
    assert next(e["sha"] for e in auth["root_tree"]["tree"] if e["path"] == "blueprint") == auth["blueprint_tree"]["sha"]
    head_before = git("rev-parse", "HEAD")
    status_before = git("ls-files", "--stage", "-z")
    assert (args.output / "baseline/blueprint").is_dir()
    assert not (args.output / "candidate").exists(), "Preserve previous proposals"
    reference = json.loads((args.output / "reference-d855-local-objects.json").read_text())
    capsule = reference["replay_capsule"]
    names = ["milestones.json", "frozen.json", "frozen_layout.json", "frozen.lock.json",
             "layout_areas.json", "atomic/catalogue.json", "evidence/complete-source-audit.json"]
    raw = {name: (args.output / "baseline/blueprint" / name).read_bytes() for name in names}
    auth_inputs = {entry["path"]: entry for entry in auth["inputs"]}
    assert set(auth_inputs) == set(names)
    for name, data in raw.items():
        expected = auth_inputs[name]
        assert len(data) == expected["bytes"] and digest(data) == expected["sha256"]
        assert hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest() == expected["git_blob"]
        binding = next(e for e in auth["blueprint_path_bindings"] if e["path"] == name)
        assert binding["sha"] == expected["git_blob"] and binding["size"] == expected["bytes"]
    baseline = {name: json.loads(value) for name, value in raw.items()}
    records = {n["id"]: n for n in baseline["milestones.json"]["nodes"]}
    catalogue = {n["id"]: n for n in baseline["atomic/catalogue.json"]["nodes"]}
    assert records[TARGET] == reference["target"] == catalogue[TARGET]
    assert records[DATA]["status"] == "proved"
    assert records[SECTIONS]["status"] == records[FREDHOLM]["status"] == "open"
    assert baseline["evidence/complete-source-audit.json"]["activeContracts"][TARGET]["nodeSha256"] == (
        "0ea54a85fd7369172901915571ebe6ee0d5a6cdafac155a74ecbb0b8e9629e3c")

    draft = copy.deepcopy(capsule["action"])
    old_label = "inactive against main " + capsule["base_commit"][:12]
    assert draft["evidence"].count(old_label) == 1
    draft["evidence"] = draft["evidence"].replace(old_label, "inactive against main " + base[:12])
    assert draft["evidence"].startswith("DRAFT ONLY")
    assert draft["needs"] == records[TARGET]["needs"] + [FREDHOLM]
    assert all(draft[k] == records[TARGET][k] for k in ["id", "title", "statement", "assumptions"])
    assert {e["node"] for e in draft["conditionalOn"]} == {SECTIONS, FREDHOLM}
    assert {k for k in set(draft) | set(records[TARGET]) if draft.get(k) != records[TARGET].get(k)} == {
        "status", "needs", "files", "evidence", "conditionalOn"}
    assert draft["files"][:len(records[TARGET]["files"])] == records[TARGET]["files"]
    assert len(draft["files"]) == len(records[TARGET]["files"]) + 8

    current_nodes, current_edges = groups(baseline["frozen_layout.json"])
    old_nodes, old_edges = reference["node_groups"], reference["incident_edge_groups"]
    next_nodes = copy.deepcopy(capsule["node_replacements"])
    next_edges = copy.deepcopy(capsule["edge_replacements"] | capsule["new_edges"])
    next_edges[EDGE]["attributes"]["id"] = "edge-relative-universal-geometric-fredholm-f0de-f37"
    incident = {key for key in current_edges if TARGET in key.split("->")}
    assert len(incident) == 4
    assert incident == {key for key in old_edges if TARGET in key.split("->")}
    assert current_nodes[TARGET] == old_nodes[TARGET]
    assert current_nodes[FREDHOLM] == old_nodes[FREDHOLM]
    assert all(current_edges[key] == old_edges[key] for key in incident)
    assert EDGE not in current_edges and EDGE in next_edges
    candidate = copy.deepcopy(baseline)
    counts = {"nodes": 0, "edges": 0, "inserted": 0}

    def replace_local(element):
        for i, child in enumerate(element.get("children", [])):
            kind = child.get("attributes", {}).get("class")
            title = next((c.get("text") for c in child.get("children", [])
                          if c["tag"].split("}")[-1] == "title"), None)
            if kind == "node" and title == TARGET:
                element["children"][i] = copy.deepcopy(next_nodes[TARGET])
                counts["nodes"] += 1
            elif kind == "edge" and title in incident:
                element["children"][i] = copy.deepcopy(next_edges[title])
                counts["edges"] += 1
            else:
                replace_local(child)

    def insert_edge(element):
        if counts["inserted"]:
            return
        for i, child in enumerate(element.get("children", [])):
            if child.get("attributes", {}).get("class") == "node":
                element["children"].insert(i, copy.deepcopy(next_edges[EDGE]))
                counts["inserted"] += 1
                return
        for child in element.get("children", []):
            insert_edge(child)

    replace_local(candidate["frozen_layout.json"])
    insert_edge(candidate["frozen_layout.json"])
    assert counts == {"nodes": 1, "edges": 4, "inserted": 1}
    changed_nodes, changed_edges = groups(candidate["frozen_layout.json"])
    assert set(changed_nodes) == set(current_nodes)
    assert set(changed_edges) == set(current_edges) | {EDGE}
    identifiers = []
    def collect_ids(element):
        identifier = element.get("attributes", {}).get("id")
        if identifier is not None:
            identifiers.append(identifier)
        for child in element.get("children", []):
            collect_ids(child)
    collect_ids(candidate["frozen_layout.json"])
    assert len(identifiers) == len(set(identifiers)), "No duplicate SVG identifiers"
    assert {key for key in current_nodes if current_nodes[key] != changed_nodes[key]} == {TARGET}
    assert {key for key in current_edges if current_edges[key] != changed_edges[key]} == incident
    assert strip_groups(baseline["frozen_layout.json"]) == strip_groups(candidate["frozen_layout.json"])
    for name in ["milestones.json", "atomic/catalogue.json"]:
        candidate[name]["nodes"] = [copy.deepcopy(draft) if n["id"] == TARGET else n
                                     for n in candidate[name]["nodes"]]
        assert len(candidate[name]["nodes"]) == len(baseline[name]["nodes"])
        assert [n for n in candidate[name]["nodes"] if n["id"] != TARGET] == [
            n for n in baseline[name]["nodes"] if n["id"] != TARGET]
    for node in candidate["frozen.json"]["nodes"]:
        if node["id"] == TARGET:
            assert FREDHOLM not in node["needs"]
            node["needs"].append(FREDHOLM)
    expected_edges = {p + "->" + n["id"] for n in candidate["frozen.json"]["nodes"] for p in n["needs"]}
    assert expected_edges == set(changed_edges)
    output_names = [name for name in names if name != "evidence/complete-source-audit.json"]
    assert all(encode(baseline[name]) == raw[name] for name in output_names)
    result = {name: (raw[name] if name == "layout_areas.json" else encode(candidate[name]))
              for name in output_names if name != "frozen.lock.json"}
    lock = candidate["frozen.lock.json"]
    lock["reason"] += (" INACTIVE f0de proposal: only the existing parameter-universal-onto action, "
                       "the missing geometric-Fredholm prerequisite, its reviewed +12 vertical offset "
                       "and four incident routes are prepared. Full proof/evidence acceptance and "
                       "the actual blueprint build remain required; all peer work is preserved.")
    lock["nodes"], lock["edges"] = len(changed_nodes), len(changed_edges)
    lock["files"] = {name: digest(result[name]) for name in ["frozen.json", "frozen_layout.json", "layout_areas.json"]}
    result["frozen.lock.json"] = encode(lock)
    report = {"status": "INACTIVE proposal; no compiler or live-blueprint acceptance",
              "base_commit": base, "base_tree": auth["root_tree"]["sha"],
              "nodes_before": len(current_nodes), "nodes_after": len(changed_nodes),
              "edges_before": len(current_edges), "edges_after": len(changed_edges),
              "unchanged_node_groups": len(current_nodes) - 1,
              "unchanged_existing_edge_groups": len(current_edges) - len(incident),
              "only_changed_node": TARGET, "only_changed_routes": sorted(incident),
              "only_added_edge": EDGE, "all_other_layout_structure_equal": True,
              "target_original_statement_assumptions_unchanged": True,
              "source_audit_unchanged_pending_acceptance": True,
              "status_counts_before": dict(Counter(n["status"] for n in records.values())),
              "status_counts_draft": dict(Counter(n["status"] for n in candidate["milestones.json"]["nodes"])),
              "baseline": {name: {"bytes": len(value), "sha256": digest(value),
                                   "git_blob": auth_inputs[name]["git_blob"]}
                           for name, value in raw.items()},
              "candidate": {name: {"bytes": len(value), "sha256": digest(value)} for name, value in result.items()},
              "checkout_head_unchanged": True, "checkout_staged_entries_unchanged": True,
              "input_mode": "authenticated raw baseline; no Git-object import",
              "reference_capsule_sha256": reference["capsule_sha256"],
              "all_747_other_metadata_nodes_unchanged": True,
              "all_f37_peer_pruning_and_regular_selection_constraints_preserved": True}
    for kind, files in [("candidate", result)]:
        for name, value in files.items():
            path = args.output / kind / "blueprint" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("xb") as stream:
                stream.write(value)
    (args.output / "preservation.json").write_bytes(encode(report))
    (args.output / "metadata-proposal.json").write_bytes(encode({"base": base, "action": draft, "activation": report["status"]}))
    assert head_before == git("rev-parse", "HEAD")
    assert status_before == git("ls-files", "--stage", "-z")
    print(json.dumps({k: report[k] for k in ["base_commit", "nodes_after", "edges_after", "unchanged_node_groups",
                                           "unchanged_existing_edge_groups", "status_counts_before", "status_counts_draft"]}, indent=2))


if __name__ == "__main__":
    main()
