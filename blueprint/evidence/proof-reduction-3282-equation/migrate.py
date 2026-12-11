#!/usr/bin/env python3
"""Apply the independently reviewed original homotopy equation-passage deduction.

This changes proof-plan metadata, never Lean proof status or the validators.
All surviving statements, assumptions, witnesses, conditional premises and
ancestor sets (apart from the explicitly retired deductions) must agree with
the pinned integration parent. The existing router connects the revised edges
between the unchanged node, panel and area geometry.
"""

import argparse
import copy
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[3]
DIRECTORY = Path("blueprint/evidence/proof-reduction-3282-equation")
HISTORY = Path("blueprint/atomic/history/proof-reduction-3282-equation-before.json")
NS = "{http://www.w3.org/2000/svg}"


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def counts(nodes):
    status = Counter(n["status"] for n in nodes.values())
    return {"nodes": len(nodes), **{key: status[key] for key in ("proved", "open", "conditional")}}


def ancestor_sets(nodes):
    result, visiting = {}, set()

    def visit(key):
        assert key in nodes, ("missing prerequisite", key)
        assert key not in visiting, ("dependency cycle", key)
        if key not in result:
            visiting.add(key)
            reached = set()
            for dep in nodes[key]["needs"]:
                reached.add(dep)
                reached.update(visit(dep))
            visiting.remove(key)
            result[key] = reached
        return result[key]

    for key in nodes:
        visit(key)
    return result


def edges(nodes):
    return {(dep, key) for key, n in nodes.items() for dep in n["needs"]}


def node_groups(svg):
    return {g.get("id").removeprefix("node-"): ET.tostring(g)
            for g in svg.iter(NS + "g") if g.get("class") == "node"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    spec = json.loads((ROOT / DIRECTORY / "spec.json").read_text())
    assert re.fullmatch(r"[0-9a-f]{40}", spec["baseline"])
    names = ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
             "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
             "blueprint/math-references.json", "blueprint/layout_areas.json",
             "blueprint/frozen.json", "blueprint/frozen_layout.json",
             "blueprint/frozen.lock.json"]
    original = {name: (ROOT / name).read_bytes() for name in names}
    data = json.loads(original["blueprint/milestones.json"])
    audit_name = "blueprint/" + data["meta"]["sourceAudit"]
    original[audit_name] = (ROOT / audit_name).read_bytes()
    for name, raw in original.items():
        expected = subprocess.check_output(["git", "show", spec["baseline"] + ":" + name], cwd=ROOT)
        assert raw == expected, ("integration-parent drift", name)
    protected_files = ["blueprint/build.py", "blueprint/template.html",
                       "blueprint/organized_layout.py", "blueprint/route_layout.py",
                       "blueprint/arrow_geometry.py", "blueprint/geometry.py",
                       "tools/lean/ci.py", "tools/lean/lean_gate.py"]
    protected = {name: sha((ROOT / name).read_bytes()) for name in protected_files}
    for name in protected_files:
        expected = subprocess.check_output(["git", "show", spec["baseline"] + ":" + name], cwd=ROOT)
        assert sha(expected) == protected[name], ("validator differs from integration parent", name)
    sys.path.insert(0, str(ROOT / "blueprint"))
    import build as builder
    from geometry import assert_geometry
    from route_layout import route_edges

    old = {n["id"]: copy.deepcopy(n) for n in data["nodes"]}
    assert len(old) == len(data["nodes"])
    assert counts(old) == spec["baselineCounts"]
    retired = set(spec["retirements"])
    assert retired <= old.keys()
    for key, entry in spec["retirements"].items():
        assert old[key]["status"] == entry["status"]
        assert entry["reason"].strip() and entry["review"]
        assert set(entry["suppliers"]) <= old.keys()
    review_paths = spec["reviews"]
    review_hashes = {p: sha((ROOT / p).read_bytes()) for p in review_paths}
    after = {k: copy.deepcopy(n) for k, n in old.items() if k not in retired}

    def expand(key, stack=()):
        assert key not in stack, ("retirement substitution cycle", key)
        if key in retired:
            return [leaf for dep in spec["retirements"][key]["suppliers"]
                    for leaf in expand(dep, stack + (key,))]
        return [key]

    changed = set()
    for key, n in after.items():
        replacement = list(dict.fromkeys(x for dep in n["needs"] for x in expand(dep)))
        if replacement != n["needs"]:
            changed.add(key)
            n["needs"] = replacement
    inherited = []
    for key, entries in spec.get("inheritedPremises", {}).items():
        assert key in retired
        assert entries == old[key].get("conditionalOn", [])
        for entry in entries:
            clause = entry["hypothesis"]
            assert clause.strip() and entry["node"] in after
            for target in spec.get("inheritedPremiseTargets", {}).get(key, [entry["node"]]):
                assert target in after
                after[target]["evidence"] += (
                    " Exact existing premise inherited from the retired checked application "
                    + key + ": " + clause)
                inherited.append({"source": key, "target": target,
                                  "producer": entry["node"], "hypothesis": clause})
                changed.add(target)
    for key, entry in spec.get("constructionChoices", {}).items():
        assert key in after and old[key]["status"] == "open"
        assert entry["evidence"].strip()
        after[key]["evidence"] += " " + entry["evidence"]
        changed.add(key)
    # Earlier reductions also preserved full premises in prose.  They are
    # transferred literally; a status label is not a substitute for them.
    inherited_text = []
    for entry in spec.get("inheritedTextPremises", []):
        source, field, clause = entry["source"], entry["field"], entry["text"]
        assert source in retired and field in {"evidence", "assumptions"} and clause.strip()
        assert old[source][field].count(clause) == 1
        for target in entry["targets"]:
            assert target in after
            after[target]["evidence"] += " " + entry.get("prefix", "") + clause
            inherited_text.append({"source": source, "target": target,
                                   "field": field, "text": clause})
            changed.add(target)
    # Remove obsolete prose saying a retired application is still Open.
    # Each exact old passage remains in the archived complete node record.
    evidence_replacements = []
    for key, entries in spec.get("evidenceReplacements", {}).items():
        assert key in after
        for entry in entries:
            assert entry["old"].strip() and entry["new"].strip()
            assert after[key]["evidence"].count(entry["old"]) == 1
            after[key]["evidence"] = after[key]["evidence"].replace(
                entry["old"], entry["new"], 1)
            evidence_replacements.append({"target": key, **entry})
        changed.add(key)
    assert changed == set(spec["consumers"]), ("unreviewed consumers", changed)
    old_ancestors = ancestor_sets(old)
    expanded_ancestors = ancestor_sets(after)
    for key in after:
        assert expanded_ancestors[key] == old_ancestors[key] - retired, (
            "a surviving mathematical prerequisite was added or lost", key)
    redundant_edges = []
    for key in sorted(changed):
        n = after[key]
        protected_inputs = {c["node"] for c in n.get("conditionalOn", [])}
        keep = []
        for dep in n["needs"]:
            redundant = dep not in protected_inputs and any(
                dep in expanded_ancestors[other] for other in n["needs"] if other != dep)
            if redundant:
                redundant_edges.append([dep, key])
            else:
                keep.append(dep)
        n["needs"] = keep
        n["evidence"] += " " + spec["consumers"][key]["evidence"]
    final_ancestors = ancestor_sets(after)
    assert final_ancestors == expanded_ancestors
    for entry in inherited:
        assert entry["hypothesis"] in after[entry["target"]]["evidence"], (
            "inherited conditional premise was changed", entry["source"], entry["target"])
    for entry in inherited_text:
        assert entry["text"] in after[entry["target"]]["evidence"], (
            "inherited prose premise was changed", entry["source"], entry["target"])
    proof_root = data["meta"]["proofRoot"]
    assert final_ancestors[proof_root] | {proof_root} == after.keys()
    for key in after:
        for field in ("id", "title", "statement", "assumptions", "status",
                      "witnesses", "conditionalOn", "files", "group"):
            assert after[key].get(field) == old[key].get(field), ("surviving contract drift", key, field)
    assert counts(after) == spec["targetCounts"]
    assert not (set(spec["preserve"]) - after.keys())
    data["nodes"] = [after[n["id"]] for n in data["nodes"] if n["id"] in after]
    for alias, targets in list(data["meta"].get("aliases", {}).items()):
        kept = [k for k in targets if k in after]
        if kept:
            data["meta"]["aliases"][alias] = kept
        else:
            del data["meta"]["aliases"][alias]
    data["meta"]["proofReduction3282Equation"] = {
        "baseline": spec["baseline"], "report": str(DIRECTORY / "README.md"),
        "before": counts(old), "after": counts(after),
        "newLeanAcceptance": False, "newObligations": 0,
        "inheritedConditionalPremises": inherited,
        "inheritedTextPremises": inherited_text,
        "evidenceReplacements": evidence_replacements,
        "constructionChoices": spec.get("constructionChoices", {})}
    builder.validate_action_inputs(data)

    audit = json.loads(original[audit_name])
    old_audit = copy.deepcopy(audit)
    for key in retired:
        del audit["activeContracts"][key]
    for key in sorted(changed):
        record = audit["activeContracts"][key]
        record["nodeSha256"] = builder.reviewed_action_digest(after[key])
        record["reviewBasis"] = list(dict.fromkeys(record["reviewBasis"] + review_paths))
        record["sourceChecks"] += spec["consumers"][key]["sourceChecks"]
    introduced_paths = {check["path"] for entry in spec["consumers"].values()
                        for check in entry["sourceChecks"]}
    for path in introduced_paths:
        expected = subprocess.check_output(["git", "show", spec["baseline"] + ":" + path], cwd=ROOT)
        assert sha((ROOT / path).read_bytes()) == sha(expected), ("source differs from integration parent", path)
    source_hash_cache = {}
    for record in audit["activeContracts"].values():
        for check in record["sourceChecks"]:
            path = check["path"]
            if path not in source_hash_cache:
                source_hash_cache[path] = sha((ROOT / path).read_bytes())
            current = source_hash_cache[path]
            previous = audit["sourceSha256"].get(path)
            assert previous is None or previous == current, ("unreviewed source drift", path)
            audit["sourceSha256"][path] = current
    audit.update(activeNodeCount=len(after), activeEdgeCount=len(edges(after)),
                 statusCounts={key: counts(after)[key] for key in ("proved", "open", "conditional")})

    catalogue = json.loads(original["blueprint/atomic/catalogue.json"])
    catalogue["nodes"] = [copy.deepcopy(after.get(n["id"], n)) for n in catalogue["nodes"]]
    previous_supports = []
    for packet_name, packet in catalogue.get("sourceEvidence", {}).items():
        if packet.get("current"):
            for record in packet.get("records", []):
                if retired & set(record.get("activeSupport", [])):
                    previous_supports.append({"packet": packet_name, **copy.deepcopy(record)})
                    record["activeSupport"] = [k for k in record["activeSupport"] if k in after]
    decisions = json.loads(original["blueprint/atomic/decisions.json"])
    old_decisions = copy.deepcopy(decisions)
    for key in retired:
        decisions["nodes"][key] = {"action": "preserve-only", "reason": spec["retirements"][key]["reason"]}
    for key in changed:
        decisions["nodes"][key]["reason"] += " Exact same-data deductions are substituted; see " + str(DIRECTORY / "README.md") + "."
    references = json.loads(original["blueprint/math-references.json"])
    old_references = {k: references["nodes"].pop(k) for k in retired}
    areas = json.loads(original["blueprint/layout_areas.json"])
    for area in areas["areas"]:
        for panel in area["panels"]:
            panel["nodeIds"] = [k for k in panel["nodeIds"] if k in after]

    svg = builder.layout_element(json.loads(original["blueprint/frozen_layout.json"]))
    old_nodes = node_groups(svg)
    assert old_nodes.keys() == old.keys()
    graph = svg.find(NS + "g")
    old_frames = [ET.tostring(g) for g in graph if g.get("class") in ("proof-area", "proof-panel")]
    removed_geometry = []
    for parent in list(svg.iter()):
        for child in list(parent):
            kind = child.get("class")
            remove = kind == "edge" or (kind == "node" and child.get("id").removeprefix("node-") in retired)
            if remove:
                removed_geometry.append(builder.layout_data(child))
                parent.remove(child)
    insert_at = next((i for i, g in enumerate(graph) if g.get("class") == "node"), len(graph))
    for source, target in sorted(edges(after)):
        group = ET.Element(NS + "g", {"id": "edge-3282-equation-" + sha((source + "->" + target).encode())[:20], "class": "edge"})
        ET.SubElement(group, NS + "title").text = source + "->" + target
        ET.SubElement(group, NS + "path", {"fill": "none", "stroke": "#8c98a2", "stroke-width": "0.7", "d": "M 0 0 L 1 1"})
        ET.SubElement(group, NS + "polygon", {"fill": "#8c98a2", "stroke": "#8c98a2", "stroke-width": "0.7", "points": "0,0 1,1 0,1"})
        graph.insert(insert_at, group)
        insert_at += 1
    transform = re.fullmatch(r"translate\(0 ([\d.]+)\)", graph.get("transform", ""))
    assert transform, "unexpected frozen coordinate system"
    height = float(transform.group(1))
    width = float(svg.get("viewBox").split()[2])
    routing = route_edges(graph, areas["areas"], width, height)
    assert node_groups(svg) == {k: v for k, v in old_nodes.items() if k in after}
    assert old_frames == [ET.tostring(g) for g in graph if g.get("class") in ("proof-area", "proof-panel")]
    geometry = assert_geometry(svg, data, areas)
    layout = builder.layout_data(svg)

    history = {"schema": 1, "baseline": spec["baseline"],
               "oldMetadataSha256": {name: sha(raw) for name, raw in original.items()},
               "oldMeta": json.loads(original["blueprint/milestones.json"])["meta"],
               "nodes": [old[k] for k in sorted(retired | changed)],
               "sourceAuditContracts": {k: old_audit["activeContracts"][k] for k in sorted(retired | changed)},
               "decisions": {k: old_decisions["nodes"][k] for k in sorted(retired | changed)},
               "mathReferences": old_references, "sourceEvidenceSupports": previous_supports,
               "layoutAreas": json.loads(original["blueprint/layout_areas.json"]),
               "removedGeometry": removed_geometry}
    assert not (ROOT / HISTORY).exists(), "refuse duplicate migration"
    outputs = {"blueprint/milestones.json": encoded(data),
               "blueprint/atomic/catalogue.json": encoded(catalogue),
               "blueprint/atomic/decisions.json": encoded(decisions),
               "blueprint/math-references.json": encoded(references),
               "blueprint/layout_areas.json": encoded(areas),
               "blueprint/frozen.json": encoded(builder.structure(data)),
               "blueprint/frozen_layout.json": encoded(layout), str(HISTORY): encoded(history)}
    entry = {"baseline": spec["baseline"], "history": str(HISTORY),
             "report": str(DIRECTORY / "migration.json"), "reviews": review_paths,
             "beforeCounts": counts(old), "afterCounts": counts(after)}
    audit["proofReduction3282Equation"] = entry
    outputs[audit_name] = encoded(audit)
    manifest = json.loads(original["blueprint/atomic/manifest.json"])
    manifest["preserved"][str(HISTORY).removeprefix("blueprint/")] = sha(outputs[str(HISTORY)])
    manifest["proofReduction3282Equation"] = entry
    outputs["blueprint/atomic/manifest.json"] = encoded(manifest)
    lock = json.loads(original["blueprint/frozen.lock.json"])
    lock.update(nodes=len(after), edges=len(edges(after)))
    lock["reason"] = "User-authorized proof simplification 3282-equation: remove only reviewed deductions; all surviving node, panel, area and viewport geometry is unchanged; revised arrows use the existing shared router."
    for name in ("frozen.json", "frozen_layout.json", "layout_areas.json"):
        lock["files"][name] = sha(outputs["blueprint/" + name])
    outputs["blueprint/frozen.lock.json"] = encoded(lock)
    report = {"schema": 1, "baseline": spec["baseline"], "before": counts(old), "after": counts(after),
              "beforeEdges": len(edges(old)), "afterEdges": len(edges(after)),
              "retired": sorted(retired), "changedConsumers": sorted(changed),
              "addedEdges": sorted(edges(after) - edges(old)), "removedEdges": sorted(edges(old) - edges(after)),
              "redundantDirectEdges": redundant_edges, "reviewSha256": review_hashes,
              "sourceChecks": {k: spec["consumers"][k]["sourceChecks"] for k in changed},
              "survivingAncestorSetsUnchangedExceptRetired": True,
              "survivingStatementsAssumptionsStatusesWitnessesConditionsUnchanged": True,
              "survivingNodePanelAreaViewportGeometryUnchanged": True,
              "routing": routing, "geometry": geometry, "protectedFiles": protected,
              "newActions": [], "statusPromotions": [], "leanCompilationClaimed": False,
              "verbatimInheritedConditionalPremises": inherited,
              "verbatimInheritedTextPremises": inherited_text,
              "evidenceReplacements": evidence_replacements,
              "constructionChoices": spec.get("constructionChoices", {}),
              "outputSha256": {name: sha(raw) for name, raw in outputs.items()}}
    outputs[str(DIRECTORY / "migration.json")] = encoded(report)
    for name, raw in original.items():
        assert (ROOT / name).read_bytes() == raw, ("concurrent metadata change", name)
    for name, digest in protected.items():
        assert sha((ROOT / name).read_bytes()) == digest, ("protected validator changed", name)
    if args.write:
        for name, raw in outputs.items():
            path = ROOT / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
    print(json.dumps({"written": args.write, "before": counts(old), "after": counts(after),
                      "edges": [len(edges(old)), len(edges(after))],
                      "changedConsumers": sorted(changed), "geometryIssues": geometry.get("issue_counts")}, indent=2))


if __name__ == "__main__":
    main()
