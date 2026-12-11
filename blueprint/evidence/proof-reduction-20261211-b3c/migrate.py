#!/usr/bin/env python3
"""Apply an exactly reviewed proof-plan migration without accepting Lean proofs.

Default/--plan: compute and report the graph changes, without any writes or routing.
--write: require exact reviewed ancestor deltas, route using the unchanged project
router, pass its independent geometry gate, then write metadata/history/receipt.
All mathematical records, replacement suppliers and source reviews come from the
supplied specification. This helper supplies no mathematical judgement.
"""

import argparse
import copy
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
import xml.etree.ElementTree as ET

NS = "{http://www.w3.org/2000/svg}"
XLINK = "{http://www.w3.org/1999/xlink}"
GENERATED = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def beneath(root, name):
    path = (root / name).resolve()
    require(path.is_relative_to(root), f"Path outside repository: {name}")
    return path


def counts(nodes):
    status = Counter(n["status"] for n in nodes.values())
    return {"nodes": len(nodes), **{key: status[key] for key in ("proved", "open", "conditional")}}


def ancestors(nodes):
    done, visiting = {}, set()

    def visit(key):
        require(key in nodes, f"Missing prerequisite: {key}")
        require(key not in visiting, f"Dependency cycle: {key}")
        if key not in done:
            visiting.add(key)
            result = set(nodes[key]["needs"])
            for dep in nodes[key]["needs"]:
                result.update(visit(dep))
            visiting.remove(key)
            done[key] = result
        return done[key]

    for key in nodes:
        visit(key)
    return done


def edges(nodes):
    return {(dep, key) for key, node in nodes.items() for dep in node["needs"]}


def nodes_svg(svg):
    return {g.get("id").removeprefix("node-"): ET.tostring(g)
            for g in svg.iter(NS + "g") if g.get("class") == "node"}


def cloned_node(old_element, old_key, record, lines, offset=None):
    """Change identifiers/visible label only; keep the exact saved ellipse."""
    result = copy.deepcopy(old_element)
    new_key = record["id"]
    require(lines and all(isinstance(s, str) and s.strip() for s in lines),
            f"Missing explicit visible label: {new_key}")
    texts = result.findall(".//" + NS + "text")
    require(len(texts) == len(lines),
            f"New label must use the old {len(texts)} text baselines: {new_key}")
    for element in result.iter():
        for field in ("id", XLINK + "href"):
            if element.get(field):
                element.set(field, element.get(field).replace(old_key, new_key))
        if element.tag == NS + "title":
            require(element.text == old_key, f"Unexpected node title: {old_key}")
            element.text = new_key
        if element.get(XLINK + "title"):
            element.set(XLINK + "title", record["title"] + " — Open · " + record["paperLabel"])
    for text, line in zip(texts, lines):
        text.text = line
    require(result.get("id") == "node-" + new_key, f"Node ID not rebound: {new_key}")
    # Do not silently resize the node or shift text baselines to fit wording.
    before_shapes = [ET.tostring(e) for e in old_element.iter() if e.tag in (NS+"ellipse", NS+"polygon")]
    after_shapes = [ET.tostring(e) for e in result.iter() if e.tag in (NS+"ellipse", NS+"polygon")]
    require(before_shapes == after_shapes, f"Reused node shape changed: {new_key}")
    if offset:
        require(offset.get("reason", "").strip(), f"New-node offset lacks explicit reviewed reason: {new_key}")
        dx, dy = float(offset["dx"]), float(offset["dy"])
        for element in result.iter():
            require(not element.get("transform"), f"Cannot offset transformed new slot: {new_key}")
            require(element.tag not in (NS+"polygon", NS+"path"), f"Only ellipse/text new slots support explicit offset: {new_key}")
            for name in ("x", "cx"):
                if element.get(name) is not None:
                    element.set(name, f"{float(element.get(name))+dx:.6f}")
            for name in ("y", "cy"):
                if element.get(name) is not None:
                    element.set(name, f"{float(element.get(name))+dy:.6f}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--spec", required=True, type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--plan", action="store_true", help="Print exact deltas; no routing or writes (default)")
    mode.add_argument("--write", action="store_true", help="Validate reviewed deltas, route, validate, and write")
    args = parser.parse_args()
    root = args.repo.resolve()
    raw_spec = args.spec.read_bytes()
    spec = json.loads(raw_spec)
    require(spec.get("schema") == 1, "Unsupported schema")
    require(re.fullmatch(r"[0-9a-f]{40}", spec["baseline"]), "Invalid baseline")
    directory = Path(spec.get("directory", "blueprint/evidence/proof-reduction-20261211-b3c"))
    history_name = spec.get("history", "blueprint/atomic/history/proof-reduction-20261211-b3c-before.json")
    report_name = str(directory / "migration.json")
    entry_key = spec.get("entryKey", "proofReduction20261211B3c")
    require(not beneath(root, history_name).exists(), "Refuse duplicate migration history")
    require(not beneath(root, report_name).exists(), "Refuse duplicate migration receipt")
    names = ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
             "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
             "blueprint/math-references.json", "blueprint/layout_areas.json",
             "blueprint/frozen.json", "blueprint/frozen_layout.json", "blueprint/frozen.lock.json"]
    original = {name: beneath(root, name).read_bytes() for name in names}
    data = json.loads(original["blueprint/milestones.json"])
    audit_name = "blueprint/" + data["meta"]["sourceAudit"]
    original[audit_name] = beneath(root, audit_name).read_bytes()
    for name, raw in original.items():
        expected = subprocess.check_output(["git", "show", spec["baseline"] + ":" + name], cwd=root)
        require(raw == expected, f"Reviewed integration-parent metadata drift: {name}")
    protected_names = ["blueprint/build.py", "blueprint/template.html", "blueprint/organized_layout.py",
                       "blueprint/route_layout.py", "blueprint/arrow_geometry.py", "blueprint/geometry.py",
                       "tools/lean/ci.py", "tools/lean/lean_gate.py"]
    protected = {name: sha(beneath(root, name).read_bytes()) for name in protected_names}
    for name, digest in protected.items():
        expected = subprocess.check_output(["git", "show", spec["baseline"] + ":" + name], cwd=root)
        require(sha(expected) == digest, f"Validator differs from integration parent: {name}")
    sys.path.insert(0, str(root / "blueprint"))
    import build as builder

    old = {node["id"]: copy.deepcopy(node) for node in data["nodes"]}
    require(len(old) == len(data["nodes"]), "Duplicate old node ID")
    require(counts(old) == spec["baselineCounts"], "Baseline count mismatch")
    retired = set(spec["retirements"])
    require(retired <= old.keys(), "Unknown retirement")
    for key, entry in spec["retirements"].items():
        require(old[key]["status"] == entry["status"] == "open", f"Only explicit Open retirements supported: {key}")
        require(entry["reason"].strip() and entry["review"], f"Unreviewed retirement: {key}")
        require(set(entry["suppliers"]) <= old.keys() | spec.get("newActions", {}).keys(), f"Unknown retirement supplier: {key}")
    reviews = spec["reviews"]
    require(reviews and len(reviews) == len(set(reviews)), "Missing or repeated review paths")
    missing_reviews = [name for name in reviews if not beneath(root, name).is_file()]
    if args.write:
        require(not missing_reviews, f"Review files are missing: {missing_reviews}")
    review_hashes = {name: sha(beneath(root, name).read_bytes()) for name in reviews if name not in missing_reviews}
    after = {key: copy.deepcopy(node) for key, node in old.items() if key not in retired}
    added = spec.get("newActions", {})
    require(not (added.keys() & old.keys()), "A new action reuses an existing ID")
    slots = set()
    for key, entry in added.items():
        record = copy.deepcopy(entry["node"])
        require(record["id"] == key and record["status"] == "open", f"New action is not exact Open record: {key}")
        require(not record.get("conditionalOn"), f"Unexpected new conditional premise: {key}")
        slot = entry["reuseGeometryFrom"]
        require(slot in retired and slot not in slots, f"Invalid/repeated geometry reuse: {key}")
        require(record["group"] == old[slot]["group"], f"New action changed proof area: {key}")
        require(entry["decisionReason"].strip() and entry["sourceReview"]["sourceChecks"], f"New action lacks scope/review: {key}")
        slots.add(slot)
        after[key] = record

    def expand(key, stack=()):
        require(key not in stack, f"Retirement substitution cycle: {key}")
        if key in retired:
            return [leaf for dep in spec["retirements"][key]["suppliers"] for leaf in expand(dep, stack+(key,))]
        require(key in after, f"Unknown replacement prerequisite: {key}")
        return [key]

    for node in after.values():
        node["needs"] = list(dict.fromkeys(x for dep in node["needs"] for x in expand(dep)))
    patches = spec.get("nodePatches", {})
    promotions = spec.get("promotions", {})
    require(promotions.keys() <= old.keys()-retired, "Promotion names an unknown or retired action")
    for key, entry in promotions.items():
        require(old[key]["status"] == "open", f"Only existing Open-to-Proved promotions supported: {key}")
        require(entry.get("reason", "").strip() and entry.get("sourceReview", {}).get("sourceChecks"),
                f"Promotion lacks exact acceptance/source review: {key}")
        require(entry.get("acceptanceEvidence"), f"Promotion lacks supplied acceptance evidence paths: {key}")
        if args.write:
            for name in entry["acceptanceEvidence"]:
                require(beneath(root, name).is_file(), f"Promotion acceptance evidence missing: {name}")
    require(patches.keys() <= old.keys()-retired, "Patches may name only surviving old nodes")
    allowed_fields = {"needs", "statement", "assumptions", "evidence", "files", "witnesses"}
    for key, patch in patches.items():
        require(patch.keys() <= allowed_fields | ({"status"} if key in promotions else set()), f"Unsupported patched contract field: {key}")
        after[key].update(copy.deepcopy(patch))
    for key in promotions:
        require(after[key]["status"] == "proved", f"Promotion must explicitly patch status to proved: {key}")
    for key, node in after.items():
        require(len(node["needs"]) == len(set(node["needs"])), f"Repeated incoming edge: {key}")
        require(not (set(node["needs"]) & retired), f"Retired prerequisite remains: {key}")
    old_ancestors, new_ancestors = ancestors(old), ancestors(after)
    deltas = {}
    for key in sorted(old.keys()-retired):
        removed = old_ancestors[key]-new_ancestors[key]
        gained = new_ancestors[key]-old_ancestors[key]
        if removed or gained:
            deltas[key] = {"removed": sorted(removed), "added": sorted(gained)}
    root_key = data["meta"]["proofRoot"]
    require(new_ancestors[root_key] | {root_key} == after.keys(), "Unlisted orphan actions remain outside the full proof")
    changed = {key for key in old.keys()-retired if after[key] != old[key]}
    for key in old.keys()-retired:
        for field in ("id", "title", "group", "conditionalOn"):
            require(after[key].get(field) == old[key].get(field), f"Forbidden surviving identity/status change: {key}/{field}")
        require(after[key]["status"] == ("proved" if key in promotions else old[key]["status"]), f"Unlisted status change: {key}")
    require(counts(after) == spec["targetCounts"], f"Target count mismatch: {counts(after)}")
    require(not (set(spec.get("preserve", []))-after.keys()), "Protected mathematical action retired")
    consumer_reviews = spec.get("consumerReviews", {})
    require(consumer_reviews.keys() == changed, f"Exactly every changed survivor needs a source review: missing={changed-consumer_reviews.keys()} extra={consumer_reviews.keys()-changed}")
    for key in changed:
        require(consumer_reviews[key]["sourceChecks"], f"Missing changed source checks: {key}")
    data["nodes"] = [after[node["id"]] for node in data["nodes"] if node["id"] in after]
    for entry in added.values():
        old_index = next(i for i, n in enumerate(json.loads(original["blueprint/milestones.json"])["nodes"]) if n["id"] == entry["reuseGeometryFrom"])
        preceding = {n["id"] for n in json.loads(original["blueprint/milestones.json"])["nodes"][:old_index]}
        insert = sum(n["id"] in preceding for n in data["nodes"])
        data["nodes"].insert(insert, after[entry["node"]["id"]])
    for alias, targets in list(data["meta"].get("aliases", {}).items()):
        kept = [key for key in targets if key in after]
        if kept:
            data["meta"]["aliases"][alias] = kept
        else:
            del data["meta"]["aliases"][alias]
    data["meta"].setdefault("aliases", {}).update(spec.get("aliases", {}))
    for alias, targets in data["meta"]["aliases"].items():
        require(alias not in after and targets and set(targets) <= after.keys(), f"Invalid alias: {alias}")
    builder.validate_action_inputs(data)
    graph_report = {"schema": 1, "baseline": spec["baseline"], "beforeCounts": counts(old), "afterCounts": counts(after),
                    "beforeEdges": len(edges(old)), "afterEdges": len(edges(after)), "retired": sorted(retired),
                    "addedOpen": sorted(added), "changedConsumers": sorted(changed), "ancestorDeltas": deltas,
                    "newActionAncestors": {key: sorted(new_ancestors[key]) for key in added},
                    "addedEdges": sorted(edges(after)-edges(old)), "removedEdges": sorted(edges(old)-edges(after)),
                    "leanCompilationClaimed": False, "statusPromotions": sorted(promotions), "noWrites": not args.write,
                    "missingReviews": missing_reviews}
    if not args.write:
        print(json.dumps(graph_report, ensure_ascii=False, indent=2))
        return
    require(spec.get("expectedAncestorDeltas") == deltas, "Ancestor changes differ from independently reviewed exact deltas; inspect --plan")

    audit = json.loads(original[audit_name]); old_audit = copy.deepcopy(audit)
    for key in retired:
        del audit["activeContracts"][key]
    for key in changed:
        if key in promotions:
            audit["activeContracts"][key] = copy.deepcopy(promotions[key]["sourceReview"])
        review = audit["activeContracts"][key]
        review["nodeSha256"] = builder.reviewed_action_digest(after[key])
        review["reviewBasis"] = list(dict.fromkeys(review["reviewBasis"]+reviews+consumer_reviews[key].get("reviewBasis", [])))
        review["sourceChecks"] += copy.deepcopy(consumer_reviews[key]["sourceChecks"])
    for key, entry in added.items():
        audit["activeContracts"][key] = copy.deepcopy(entry["sourceReview"])
        review = audit["activeContracts"][key]
        review["nodeSha256"] = builder.reviewed_action_digest(after[key])
        review["reviewBasis"] = list(dict.fromkeys(review.get("reviewBasis", [])+reviews))
    reviewed_updates = spec.get("reviewedSourceUpdates", {})
    require(isinstance(reviewed_updates, dict), "reviewedSourceUpdates must map paths to exact current SHA256")
    required_sources = {name for node in after.values() for name in node["files"]}
    required_sources.update(check["path"] for rec in audit["activeContracts"].values() for check in rec["sourceChecks"])
    for name in audit["sourceSha256"].keys() | required_sources | reviewed_updates.keys():
        current = sha(beneath(root, name).read_bytes())
        previous = audit["sourceSha256"].get(name)
        if name in reviewed_updates:
            require(current == reviewed_updates[name], f"Reviewed source update hash mismatch: {name}")
        elif previous is not None:
            require(current == previous, f"Unreviewed source drift: {name}")
        else:
            expected = subprocess.check_output(["git", "show", spec["baseline"]+":"+name], cwd=root)
            require(current == sha(expected), f"New source check differs from integration parent: {name}")
        audit["sourceSha256"][name] = current
    audit.update(activeNodeCount=len(after), activeEdgeCount=len(edges(after)),
                 statusCounts={key: counts(after)[key] for key in ("proved", "open", "conditional")})
    catalogue = json.loads(original["blueprint/atomic/catalogue.json"])
    catalogue["nodes"] = [copy.deepcopy(after.get(node["id"], node)) for node in catalogue["nodes"]]
    catalogue_ids = {node["id"] for node in catalogue["nodes"]}
    require(not (added.keys() & catalogue_ids), "New ID already exists in preserved catalogue")
    catalogue["nodes"] += [copy.deepcopy(after[key]) for key in added]
    old_supports = []
    for packet_name, packet in catalogue.get("sourceEvidence", {}).items():
        if packet.get("current"):
            for record in packet.get("records", []):
                if retired & set(record.get("activeSupport", [])):
                    old_supports.append({"packet": packet_name, **copy.deepcopy(record)})
                    record["activeSupport"] = [key for key in record["activeSupport"] if key in after]
    decisions = json.loads(original["blueprint/atomic/decisions.json"]); old_decisions = copy.deepcopy(decisions)
    for key in retired:
        decisions["nodes"][key] = {"action": "preserve-only", "reason": spec["retirements"][key]["reason"]}
    for key in changed:
        require(decisions["nodes"][key]["action"] == "keep", f"Changed survivor not previously retained: {key}")
        decisions["nodes"][key]["reason"] += " Reviewed proof-plan reduction; see " + str(directory/"README.md") + "."
    for key, entry in added.items():
        decisions["nodes"][key] = {"action": "keep", "reason": entry["decisionReason"]}
    references = json.loads(original["blueprint/math-references.json"])
    retired_references = {key: references["nodes"].pop(key) for key in retired}
    for key, entry in added.items():
        references["nodes"][key] = copy.deepcopy(entry["referenceBinding"])
    areas = json.loads(original["blueprint/layout_areas.json"])
    for area in areas["areas"]:
        for panel in area["panels"]:
            old_members = list(panel["nodeIds"])
            panel["nodeIds"] = [key for key in old_members if key in after]
            for key, entry in added.items():
                if entry["reuseGeometryFrom"] in old_members:
                    insert = sum(member in panel["nodeIds"] for member in old_members[:old_members.index(entry["reuseGeometryFrom"])])
                    panel["nodeIds"].insert(insert, key)
    members = [key for area in areas["areas"] for panel in area["panels"] for key in panel["nodeIds"]]
    require(len(members) == len(set(members)) and set(members) == after.keys(), "Visual membership mismatch")

    from geometry import assert_geometry
    from route_layout import route_edges
    svg = builder.layout_element(json.loads(original["blueprint/frozen_layout.json"]))
    old_node_bytes = nodes_svg(svg)
    require(old_node_bytes.keys() == old.keys(), "Baseline frozen node inventory differs")
    graph = svg.find(NS+"g")
    viewport = copy.deepcopy(svg.attrib)
    old_frames = [ET.tostring(g) for g in graph if g.get("class") in ("proof-area", "proof-panel")]
    old_elements = {g.get("id").removeprefix("node-"): copy.deepcopy(g) for g in graph if g.get("class") == "node"}
    removed_geometry = []
    for parent in list(svg.iter()):
        for child in list(parent):
            kind = child.get("class")
            if kind == "edge" or (kind == "node" and child.get("id").removeprefix("node-") in retired):
                removed_geometry.append(builder.layout_data(child)); parent.remove(child)
    for key, entry in added.items():
        graph.append(cloned_node(old_elements[entry["reuseGeometryFrom"]], entry["reuseGeometryFrom"], after[key], entry["labelLines"], entry.get("geometryOffset")))
    expected_nodes = {key: value for key, value in old_node_bytes.items() if key in after}
    expected_nodes.update({key: ET.tostring(cloned_node(old_elements[entry["reuseGeometryFrom"]], entry["reuseGeometryFrom"], after[key], entry["labelLines"], entry.get("geometryOffset"))) for key, entry in added.items()})
    insert = next((i for i, g in enumerate(graph) if g.get("class") == "node"), len(graph))
    for source, target in sorted(edges(after)):
        group = ET.Element(NS+"g", {"id": "edge-b3c-"+sha((source+"->"+target).encode())[:20], "class": "edge"})
        ET.SubElement(group, NS+"title").text = source+"->"+target
        ET.SubElement(group, NS+"path", {"fill": "none", "stroke": "#8c98a2", "stroke-width": "0.7", "d": "M 0 0 L 1 1"})
        ET.SubElement(group, NS+"polygon", {"fill": "#8c98a2", "stroke": "#8c98a2", "stroke-width": "0.7", "points": "0,0 1,1 0,1"})
        graph.insert(insert, group); insert += 1
    transform = re.fullmatch(r"translate\(0 ([\d.]+)\)", graph.get("transform", ""))
    require(transform is not None, "Unexpected frozen coordinate system")
    routing = route_edges(graph, areas["areas"], float(svg.get("viewBox").split()[2]), float(transform.group(1)))
    require(nodes_svg(svg) == expected_nodes, "Frozen surviving/reused node geometry changed")
    require(old_frames == [ET.tostring(g) for g in graph if g.get("class") in ("proof-area", "proof-panel")], "Panel/area geometry changed")
    require(svg.attrib == viewport, "Viewport changed")
    geometry = assert_geometry(svg, data, areas)
    layout = builder.layout_data(svg)
    history = {"schema": 1, "baseline": spec["baseline"], "oldMetadataSha256": {name: sha(raw) for name, raw in original.items()},
               "oldMeta": json.loads(original["blueprint/milestones.json"])["meta"],
               "nodes": [old[key] for key in sorted(retired | changed)],
               "sourceAuditContracts": {key: old_audit["activeContracts"][key] for key in sorted(retired | changed)},
               "decisions": {key: old_decisions["nodes"][key] for key in sorted(retired | changed)},
               "mathReferences": retired_references, "sourceEvidenceSupports": old_supports,
               "layoutAreas": json.loads(original["blueprint/layout_areas.json"]), "removedGeometry": removed_geometry}
    entry = {"baseline": spec["baseline"], "history": history_name, "report": report_name, "reviews": reviews,
             "beforeCounts": counts(old), "afterCounts": counts(after), "newActions": sorted(added),
             "statusPromotions": sorted(promotions), "leanCompilationByHelper": False,
             "acceptanceEvidenceSuppliedByReviewer": {key: entry["acceptanceEvidence"] for key, entry in promotions.items()}}
    require(entry_key not in data["meta"] and entry_key not in audit, "Migration entry already exists")
    meta_patch = spec.get("metaPatch", {})
    require(meta_patch.keys() <= {"derivedWitnessBindings"}, "Unsupported meta patch")
    data["meta"].update(copy.deepcopy(meta_patch))
    data["meta"][entry_key] = entry
    audit[entry_key] = entry
    outputs = {"blueprint/milestones.json": encoded(data), "blueprint/atomic/catalogue.json": encoded(catalogue),
               "blueprint/atomic/decisions.json": encoded(decisions), "blueprint/math-references.json": encoded(references),
               "blueprint/layout_areas.json": encoded(areas), "blueprint/frozen.json": encoded(builder.structure(data)),
               "blueprint/frozen_layout.json": encoded(layout), audit_name: encoded(audit), history_name: encoded(history)}
    manifest = json.loads(original["blueprint/atomic/manifest.json"])
    manifest["preserved"][history_name.removeprefix("blueprint/")] = sha(outputs[history_name])
    manifest[entry_key] = entry
    # Its historical counts stay intact; the new entry carries the current census.
    outputs["blueprint/atomic/manifest.json"] = encoded(manifest)
    lock = json.loads(original["blueprint/frozen.lock.json"])
    lock.update(nodes=len(after), edges=len(edges(after)))
    lock["reason"] = spec.get("layoutReason", "User-authorized proof reduction b3c: preserve all surviving node/panel/area/viewport geometry, reuse retired slots for separately paid local actions, route all arrows with unchanged shared geometry.")
    for name in ("frozen.json", "frozen_layout.json", "layout_areas.json"):
        lock["files"][name] = sha(outputs["blueprint/"+name])
    outputs["blueprint/frozen.lock.json"] = encoded(lock)
    report = {**graph_report, "noWrites": False, "specSha256": sha(raw_spec), "reviewSha256": review_hashes,
              "routing": routing, "geometry": geometry, "protectedFiles": protected,
              "survivingNodePanelAreaViewportGeometryUnchanged": True,
              "newActionGeometryReuse": {key: {"source": entry["reuseGeometryFrom"], "offset": entry.get("geometryOffset")} for key, entry in added.items()},
              "sourceChecks": {key: consumer_reviews[key]["sourceChecks"] for key in changed},
              "outputSha256": {name: sha(raw) for name, raw in outputs.items()}}
    outputs[report_name] = encoded(report)
    for name, raw in original.items():
        require(beneath(root, name).read_bytes() == raw, f"Concurrent metadata change: {name}")
    for name, digest in protected.items():
        require(sha(beneath(root, name).read_bytes()) == digest, f"Protected validator changed: {name}")
    for name, raw in outputs.items():
        path = beneath(root, name); path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(raw)
    print(json.dumps({"written": True, "before": counts(old), "after": counts(after), "routing": routing,
                      "geometryIssues": geometry.get("issue_counts"), "report": report_name}, indent=2))


if __name__ == "__main__":
    main()
