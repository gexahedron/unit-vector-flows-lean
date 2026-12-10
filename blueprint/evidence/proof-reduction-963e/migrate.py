#!/usr/bin/env python3
"""Apply the explicitly reviewed raw/local-S and direct-deduction reduction.

Adapted from the abd9 migration. Only the exact contract fields listed in the
checked specification may change. The original validator remains unchanged.
Two obsolete Conditional applications are preserved in history with their
complete old premise text. Every surviving status and witness is unchanged.
All node positions, sizes, panel frames and the viewport remain unchanged.


No mathematical patch, acceptance decision, or compiler result is invented here.
The specification lists exact retirements/promotions and before/after counts. The
separate patch file supplies reviewed statements, prerequisites and source checks.
Only individually specified node offsets are permitted; all other node geometry,
all area/panel frames, and the viewport remain unchanged.
Default: inspect a dry run. --write writes only the reported blueprint metadata
and sparse preservation records. Run the unchanged blueprint/build.py afterwards.

Patch schema (all but reviewBasis and retirementReasons may be omitted):
  nodePatches: {id: {field: value}}, dropFields: {id: [field]},
  retirementReasons: {retired_id: reason}, reviewBasis: [repository path],
  sourceChecks: {id: [existing source-audit check shape]}, aliases: {id: [targets]},
  metaPatch: {...}, reviewedSourceUpdates: [explicitly re-reviewed source paths],
  conditionalProducerRedirects: {id: {old_node: replacement_node}}.

A conditional producer redirect changes only its bookkeeping node pointer.
Its hypothesis text, order, every other field, and the conditional status must
remain byte-for-byte identical. The replacement must have been a prerequisite
of the retired producer; the independent review must prove its exact implication.
"""

import argparse
import copy
import hashlib
import importlib.util
import json
import math
import re
import subprocess
import tempfile
from collections import Counter, deque
from pathlib import Path


NS = "{http://www.w3.org/2000/svg}"
HISTORY = "blueprint/atomic/history/v2-obligation-reduction-abd9-before.json"
REPORT = "blueprint/evidence/v2-obligation-reduction-abd9-migration.json"
GENERATED = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def digest(value):
    return hashlib.sha256(value).hexdigest()


def fail_if(condition, message):
    if condition:
        raise ValueError(message)


def beneath(root, name):
    path = (root / name).resolve()
    fail_if(not path.is_relative_to(root), f"Path outside repository: {name}")
    return path


def counts(nodes):
    result = {"nodes": len(nodes)}
    result.update(Counter(n["status"] for n in nodes.values()))
    return result


def edge_set(nodes):
    return {(dep, key) for key, node in nodes.items() for dep in node["needs"]}


def ancestors(nodes):
    result, visiting = {}, set()

    def visit(key):
        fail_if(key not in nodes, f"Missing prerequisite: {key}")
        fail_if(key in visiting, f"Dependency cycle: {key}")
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


def walk(tree):
    yield tree
    for child in tree["children"]:
        yield from walk(child)


def title(group):
    return next(x["text"] for x in group["children"] if x["tag"] == NS + "title")


def element(tag, attributes=None, text=None, children=None):
    return {"tag": NS + tag, "attributes": attributes or {}, "text": text,
            "tail": "\n", "children": children or []}


def geometry(node):
    fail_if(bool(node["attributes"].get("transform")),
            "Unexpected transformed node; supply an independently reviewed router")
    ellipse = next((x for x in walk(node) if x["tag"] == NS + "ellipse"), None)
    if ellipse is not None:
        a = ellipse["attributes"]
        return tuple(float(a[k]) for k in ("cx", "cy", "rx", "ry"))
    polygon = next(x for x in walk(node) if x["tag"] == NS + "polygon")
    points = [tuple(map(float, p.split(","))) for p in polygon["attributes"]["points"].split()]
    xs, ys = zip(*points)
    return ((min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2,
            (max(xs) - min(xs)) / 2, (max(ys) - min(ys)) / 2)


NUMBER = r"[-+]?(?:\d*\.\d+|\d+\.?)(?:[eE][-+]?\d+)?"


def shifted_node(node, dx, dy):
    result = copy.deepcopy(node)
    for part in walk(result):
        a = part["attributes"]
        fail_if(bool(a.get("transform")), "Cannot offset an already transformed node")
        for field in ("x", "cx"):
            if field in a:
                a[field] = f"{float(a[field]) + dx:.2f}"
        for field in ("y", "cy"):
            if field in a:
                a[field] = f"{float(a[field]) + dy:.2f}"
        fail_if("points" in a or "d" in a, "Reviewed node offset supports ellipse/text nodes only")
    return result


def translated_path(group):
    """Normalize the existing Graphviz M/C path into graph coordinates."""
    transform = group["attributes"].get("transform", "")
    if transform:
        match = re.fullmatch(r"translate\(\s*(" + NUMBER + r")[ ,]+(" + NUMBER + r")\s*\)", transform)
        fail_if(match is None, f"Unsupported original edge transform: {transform}")
        tx, ty = map(float, match.groups())
    else:
        tx = ty = 0.0
    path = next(x for x in group["children"] if x["tag"] == NS + "path")
    tokens = re.findall(NUMBER + r"|[A-Za-z]", path["attributes"]["d"])
    fail_if(any(t.isalpha() and t not in {"M", "C", "L"} for t in tokens),
            "Unsupported original edge path; refuse to guess coordinates")
    result, numeric = [], []
    parity = 0
    for token in tokens:
        if token in {"M", "C", "L"}:
            result.append(token)
        else:
            number = float(token) + (tx if parity == 0 else ty)
            result.append(f"{number:.6f}")
            numeric.append(number)
            parity = 1 - parity
    fail_if(parity != 0 or len(numeric) < 4, "Malformed original edge path")
    return " ".join(result), numeric[:2], numeric[-2:], (tx, ty)


def old_route(source, target, old_edges, retired):
    forward = {}
    for a, b in sorted(old_edges):
        forward.setdefault(a, []).append(b)
    queue, seen = deque([(source, [])]), {source}
    while queue:
        node, route = queue.popleft()
        for nxt in forward.get(node, []):
            extended = route + [(node, nxt)]
            if nxt == target:
                return extended
            if nxt in retired and nxt not in seen:
                seen.add(nxt)
                queue.append((nxt, extended))
    return None


def new_edge(source, target, original, retired, nodes, area_of, panel_of):
    route = old_route(source, target, set(original), retired)
    same_panel = panel_of[source] == panel_of[target]
    color, width, opacity = ("#8c98a2", "0.7", ".72") if same_panel else ("#aebbc6", "0.6", ".28")
    attributes = {"id": "edge-reduction-" + digest((source + "->" + target).encode())[:20],
                  "class": "edge", "opacity": opacity,
                  "data-cross-area": str(area_of[source] != area_of[target]).lower(),
                  "data-cross-panel": str(not same_panel).lower()}
    arrow = None
    if route:
        parts = []
        for index, key in enumerate(route):
            part, start, end, translation = translated_path(original[key])
            if index:
                part = re.sub(r"^M\b", "L", part)
            parts.append(part)
        path_d = " ".join(parts)
        final = original[route[-1]]
        polygon = next((x for x in final["children"] if x["tag"] == NS + "polygon"), None)
        if polygon is not None:
            tx, ty = translation
            pts = [tuple(map(float, p.split(","))) for p in polygon["attributes"]["points"].split()]
            arrow = " ".join(f"{x + tx:.6f},{y + ty:.6f}" for x, y in pts)
    else:
        sx, sy, rx, ry = geometry(nodes[source])
        tx, ty, qx, qy = geometry(nodes[target])
        dx, dy = tx - sx, ty - sy
        length = math.hypot(dx, dy)
        fail_if(length == 0, f"Coincident edge endpoints: {source}, {target}")
        ux, uy = dx / length, dy / length
        # Ellipse intersection; the only box is the final target, where the
        # conservative inscribed ellipse endpoint stays within the fixed box.
        sr = 1 / math.sqrt((ux / rx) ** 2 + (uy / ry) ** 2)
        tr = 1 / math.sqrt((ux / qx) ** 2 + (uy / qy) ** 2)
        x0, y0 = sx + ux * sr, sy + uy * sr
        tipx, tipy = tx - ux * tr, ty - uy * tr
        x1, y1 = tipx - ux * 6, tipy - uy * 6
        path_d = (f"M{x0:.6f},{y0:.6f} C{x0 + (x1-x0)/3:.6f},{y0 + (y1-y0)/3:.6f} "
                  f"{x0 + 2*(x1-x0)/3:.6f},{y0 + 2*(y1-y0)/3:.6f} {x1:.6f},{y1:.6f}")
        arrow = (f"{tipx:.6f},{tipy:.6f} {x1-uy*2:.6f},{y1+ux*2:.6f} "
                 f"{x1+uy*2:.6f},{y1-ux*2:.6f} {tipx:.6f},{tipy:.6f}")
    children = [element("title", text=source + "->" + target),
                element("path", {"fill": "none", "stroke": color, "stroke-width": width, "d": path_d})]
    if arrow:
        children.append(element("polygon", {"fill": color, "stroke": color,
                                            "stroke-width": width, "points": arrow}))
    return element("g", attributes, "\n", children), route


def main():
    global HISTORY, REPORT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--spec", required=True, type=Path)
    parser.add_argument("--patches", required=True, type=Path)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--history", default=HISTORY)
    parser.add_argument("--report", default=REPORT)
    parser.add_argument("--audit-key", default="v2ObligationReductionAbd9")
    parser.add_argument("--layout-note", default="User-authorized structural proof simplification: retire the reviewed duplicate obligations, retain every panel, and preserve all surviving positions except the single documented result-node offset needed to keep its now-direct prerequisite above it.")
    args = parser.parse_args()
    HISTORY, REPORT = args.history, args.report
    root = args.repo.resolve()
    spec, patches = (json.loads(p.read_text()) for p in (args.spec, args.patches))
    fail_if(spec.get("schema") != 1, "Unsupported reduction specification")
    fail_if(not re.fullmatch(r"[0-9a-f]{40}", spec["baseline"]), "Invalid source baseline")
    fail_if(spec.get("addedOpen"), "This bounded migration adds no Open action")
    names = ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
             "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
             "blueprint/math-references.json", "blueprint/layout_areas.json",
             "blueprint/frozen.json", "blueprint/frozen_layout.json", "blueprint/frozen.lock.json"]
    original_bytes = {name: beneath(root, name).read_bytes() for name in names}
    data = json.loads(original_bytes[names[0]])
    audit_name = "blueprint/" + data["meta"]["sourceAudit"]
    names.append(audit_name)
    original_bytes[audit_name] = beneath(root, audit_name).read_bytes()
    for name in names:
        baseline = subprocess.run(["git", "show", spec["baseline"] + ":" + name], cwd=root,
                                  check=True, stdout=subprocess.PIPE).stdout
        fail_if(original_bytes[name] != baseline, f"Reviewed baseline metadata drift: {name}")
    untouched = {name: digest(beneath(root, name).read_bytes()) for name in
                 ("blueprint/build.py", "blueprint/template.html", "blueprint/organized_layout.py")}
    build_spec = importlib.util.spec_from_file_location("reviewed_blueprint_builder", root / "blueprint/build.py")
    builder = importlib.util.module_from_spec(build_spec)
    build_spec.loader.exec_module(builder)
    old = {n["id"]: copy.deepcopy(n) for n in data["nodes"]}
    fail_if(len(old) != len(data["nodes"]) or counts(old) != spec["baselineCounts"], "Baseline action counts differ")
    retired = set(spec["retireOpen"] + spec["retireConditional"] + spec["retireProved"])
    fail_if(len(retired) != len(spec["retireOpen"]) + len(spec["retireConditional"]) + len(spec["retireProved"]), "Duplicate retirement")
    fail_if(not retired <= old.keys(), "Unknown retired action")
    for key in spec["retireOpen"]:
        fail_if(old[key]["status"] != "open", f"Retirement status changed: {key}")
    for key in spec["retireConditional"]:
        fail_if(old[key]["status"] != "conditional", f"Retirement status changed: {key}")
    for key in spec["retireProved"]:
        fail_if(old[key]["status"] != "proved", f"Retirement status changed: {key}")
    reasons = patches.get("retirementReasons", {})
    fail_if(set(reasons) != retired or any(not r.strip() for r in reasons.values()), "Every retirement needs its own reviewed reason")
    review_basis = patches.get("reviewBasis", [])
    fail_if(not review_basis or len(review_basis) != len(set(review_basis)), "Missing/duplicate review basis")
    review_sha = {name: digest(beneath(root, name).read_bytes()) for name in review_basis}
    after = {k: copy.deepcopy(n) for k, n in old.items() if k not in retired}
    node_patches, drops = patches.get("nodePatches", {}), patches.get("dropFields", {})
    fail_if(not (node_patches.keys() | drops.keys()) <= after.keys(), "Patch names a retired or unknown node")
    for key, fields in node_patches.items():
        fail_if(set(fields) & {"id", "group", "status", "witnesses", "conditionalOn"}, f"Surviving identity/status/witness cannot change: {key}")
        for field in set(fields) & {"title", "statement", "assumptions"}:
            fail_if(field not in spec["reviewedContractFields"].get(key, []), f"Unlisted mathematical patch: {key}/{field}")
        after[key].update(copy.deepcopy(fields))
    for key, fields in drops.items():
        fail_if(set(fields) & {"id", "title", "group", "needs", "statement", "status", "files"}, f"Cannot drop required fields: {key}")
        for field in fields:
            after[key].pop(field, None)

    def expand(key, stack=()):
        fail_if(key in stack, f"Cycle through retired wrappers: {key}")
        fail_if(key not in old, f"Unknown dependency: {key}")
        if key in retired:
            return [leaf for dep in old[key]["needs"] for leaf in expand(dep, stack + (key,))]
        return [key]

    affected = set(node_patches) | set(drops)
    for key, node in after.items():
        expanded = list(dict.fromkeys(leaf for dep in node["needs"] for leaf in expand(dep)))
        if expanded != node["needs"]:
            affected.add(key)
        node["needs"] = expanded
    before_reduction = ancestors(after)
    removed_redundant = []
    for key in sorted(affected):
        node = after[key]
        protected = {entry["node"] for entry in node.get("conditionalOn", [])}
        keep = []
        for dep in node["needs"]:
            redundant = dep not in protected and any(dep in before_reduction[other]
                for other in node["needs"] if other != dep)
            if redundant:
                removed_redundant.append([dep, key])
            else:
                keep.append(dep)
        node["needs"] = keep
    final_ancestors = ancestors(after)
    fail_if(final_ancestors != before_reduction, "Local transitive reduction changed reachability")
    proof_root = data["meta"]["proofRoot"]
    fail_if(final_ancestors[proof_root] | {proof_root} != after.keys(),
            "Unlisted orphan actions remain; review the explicit retirement set")
    for key in spec["preserve"]:
        if key in old:
            fail_if(key not in after, f"Protected mathematical obligation removed: {key}")
    redirects = patches.get("conditionalProducerRedirects", {})
    fail_if(not set(redirects) <= after.keys(), "Unknown conditional redirect owner")
    old_ancestors = ancestors(old)
    for key in after:
        for field in ("title", "statement", "assumptions", "status", "witnesses"):
            expected = node_patches.get(key, {}).get(field, old[key].get(field))
            if field in spec["reviewedContractFields"].get(key, []):
                fail_if(field not in node_patches.get(key, {}), f"Missing reviewed patch: {key}/{field}")
                fail_if(after[key].get(field) != expected, f"Reviewed contract differs: {key}/{field}")
            else:
                fail_if(after[key].get(field) != old[key].get(field),
                        f"Unlisted surviving contract changed: {key}/{field}")
        original_conditions = copy.deepcopy(old[key].get("conditionalOn"))
        for source, target in redirects.get(key, {}).items():
            fail_if(source not in retired or target not in after
                    or target not in old_ancestors[source],
                    f"Unreviewed conditional producer redirect: {key}/{source}/{target}")
            fail_if(not original_conditions
                    or sum(c["node"] == source for c in original_conditions) != 1,
                    f"Ambiguous conditional producer redirect: {key}/{source}")
            for condition in original_conditions:
                if condition["node"] == source:
                    condition["node"] = target
        fail_if(after[key].get("conditionalOn") != original_conditions,
                f"Conditional hypothesis changed beyond its declared pointer: {key}")
    promoted = set(spec["promoteOpen"] + spec["promoteConditional"])
    actual_promoted = {key for key in after if after[key]["status"] != old[key]["status"]}
    fail_if(actual_promoted != promoted, "Status changes differ from the explicit reviewed promotion list")
    for key in promoted:
        fail_if(after[key]["status"] != "proved", f"Unexpected promoted status: {key}")
    fail_if(counts(after) != spec["reviewedTargetCounts"], f"Unexpected target counts: {counts(after)}")
    data["nodes"] = [after[n["id"]] for n in data["nodes"] if n["id"] in after]
    meta_patch = patches.get("metaPatch", {})
    fail_if(set(meta_patch) & {"proofRoot", "groups", "sections", "sourceAudit", "aliases",
                              "archive", "previousView", "atomicPlan", "actionContractVersion",
                              "statusPolicy"}, "Structural/validation metadata cannot be replaced")
    data["meta"].update(copy.deepcopy(meta_patch))
    fail_if(data["meta"]["proofRoot"] != proof_root, "The graph theorem root cannot change")
    for alias, targets in list(data["meta"].get("aliases", {}).items()):
        surviving = [key for key in targets if key in after]
        if surviving:
            data["meta"]["aliases"][alias] = surviving
        else:
            del data["meta"]["aliases"][alias]
    data["meta"].setdefault("aliases", {}).update(patches.get("aliases", {}))
    for alias, targets in data["meta"]["aliases"].items():
        fail_if(alias in after or not targets or not set(targets) <= after.keys(), f"Invalid bookmark: {alias}")
    builder.validate_action_inputs(data)
    changed = {key for key in after if after[key] != old[key]}
    fail_if(not set(patches.get("sourceChecks", {})) <= changed, "Source-check replacement outside changed contracts")
    audit = json.loads(original_bytes[audit_name])
    old_audit = copy.deepcopy(audit)
    for key in retired:
        del audit["activeContracts"][key]
    for key in sorted(changed):
        check = audit["activeContracts"][key]
        check["nodeSha256"] = builder.reviewed_action_digest(after[key])
        check["reviewBasis"] = list(dict.fromkeys(check["reviewBasis"] + review_basis))
        if key in patches.get("sourceChecks", {}):
            check["sourceChecks"] = copy.deepcopy(patches["sourceChecks"][key])
        fail_if(not check["sourceChecks"], f"No source checks for changed action: {key}")
    needed_sources = {name for node in after.values() for name in node["files"]}
    needed_sources.update(check["path"] for entry in audit["activeContracts"].values() for check in entry["sourceChecks"])
    allowed_sources = set(patches.get("reviewedSourceUpdates", []))
    for name in sorted(needed_sources | allowed_sources):
        current = digest(beneath(root, name).read_bytes())
        previous = audit["sourceSha256"].get(name)
        fail_if(previous is not None and current != previous and name not in allowed_sources,
                f"Unreviewed source drift: {name}")
        if previous is None or name in allowed_sources:
            audit["sourceSha256"][name] = current
    audit.update(activeNodeCount=len(after), activeEdgeCount=len(edge_set(after)),
                 statusCounts=dict(Counter(n["status"] for n in after.values())))
    catalogue = json.loads(original_bytes["blueprint/atomic/catalogue.json"])
    catalogue["nodes"] = [copy.deepcopy(after.get(n["id"], n)) for n in catalogue["nodes"]]
    old_supports = []
    for packet_name, packet in catalogue.get("sourceEvidence", {}).items():
        if packet.get("current"):
            for record in packet.get("records", []):
                support = record.get("activeSupport", [])
                if retired & set(support):
                    old_supports.append({"packet": packet_name, "path": record["path"], "activeSupport": support})
                    record["activeSupport"] = [key for key in support if key in after]
    decisions = json.loads(original_bytes["blueprint/atomic/decisions.json"])
    old_decisions = copy.deepcopy(decisions)
    for key in retired:
        decisions["nodes"][key] = {"action": "preserve-only", "reason": reasons[key]}
    for key in changed:
        decisions["nodes"][key]["action"] = "keep"
        decisions["nodes"][key]["reason"] += " Reviewed reduced proof route; see " + ", ".join(review_basis) + "."
    references = json.loads(original_bytes["blueprint/math-references.json"])
    retired_references = {key: references["nodes"].pop(key) for key in retired}
    areas = json.loads(original_bytes["blueprint/layout_areas.json"])
    old_areas = copy.deepcopy(areas)
    for area in areas["areas"]:
        for panel in area["panels"]:
            panel["nodeIds"] = [key for key in panel["nodeIds"] if key in after]
    area_of = {key: area["id"] for area in areas["areas"] for panel in area["panels"] for key in panel["nodeIds"]}
    panel_of = {key: panel["id"] for area in areas["areas"] for panel in area["panels"] for key in panel["nodeIds"]}
    fail_if(area_of.keys() != after.keys(), "Visual membership no longer equals active actions")
    layout = json.loads(original_bytes["blueprint/frozen_layout.json"])
    old_layout = copy.deepcopy(layout)
    svg_nodes = {g["attributes"]["id"].removeprefix("node-"): g for g in walk(layout)
                 if g["attributes"].get("class") == "node"}
    svg_edges = {tuple(title(g).split("->")): g for g in walk(layout)
                 if g["attributes"].get("class") == "edge"}
    baseline_svg_nodes = {g["attributes"]["id"].removeprefix("node-"): g for g in walk(old_layout)
                          if g["attributes"].get("class") == "node"}
    baseline_svg_edges = {tuple(title(g).split("->")): g for g in walk(old_layout)
                          if g["attributes"].get("class") == "edge"}
    old_edges, final_edges = edge_set(old), edge_set(after)
    fail_if(svg_nodes.keys() != old.keys() or svg_edges.keys() != old_edges, "Frozen geometry does not match the baseline graph")
    adjustments = spec.get("layoutAdjustments", {})
    fail_if(not set(adjustments) <= after.keys(), "Unknown or retired adjusted node")
    for key, offset in adjustments.items():
        fail_if(not offset.get("reason"), f"Missing independent reason for node offset: {key}")
        updated = shifted_node(svg_nodes[key], offset["dx"], offset["dy"])
        svg_nodes[key].clear()
        svg_nodes[key].update(updated)
    rerouted = {edge for edge in old_edges & final_edges if set(edge) & adjustments.keys()}
    for source, target in final_edges:
        if panel_of[source] == panel_of[target]:
            fail_if(geometry(svg_nodes[source])[1] >= geometry(svg_nodes[target])[1],
                    f"Frozen panel order conflicts with new prerequisite: {source} -> {target}")
    label_patches = spec.get("labelPatches", {})
    fail_if(not set(label_patches) <= after.keys(), "Unknown label patch")
    for key, lines in label_patches.items():
        fail_if("title" not in spec["reviewedContractFields"].get(key, []), f"Unreviewed title: {key}")
        texts = [part for part in walk(svg_nodes[key]) if part["tag"] == NS + "text"]
        fail_if(len(texts) != len(lines), f"Label line count changed: {key}")
        for part, line in zip(texts, lines):
            part["text"] = line
    removed_geometry = [copy.deepcopy(baseline_svg_nodes[key]) for key in set(adjustments) | set(label_patches)]

    def prune(tree):
        children = []
        for child in tree["children"]:
            kind = child["attributes"].get("class")
            remove = ((kind == "node" and child["attributes"]["id"].removeprefix("node-") in retired)
                      or (kind == "edge" and (tuple(title(child).split("->")) not in final_edges
                                             or tuple(title(child).split("->")) in rerouted)))
            if remove:
                removed_geometry.append(copy.deepcopy(child))
            else:
                prune(child)
                children.append(child)
        tree["children"] = children

    prune(layout)
    graph = next(g for g in walk(layout) if g["attributes"].get("class") == "graph")
    insert_at = next((i for i, g in enumerate(graph["children"]) if g["attributes"].get("class") == "node"), len(graph["children"]))
    routes = {}
    for source, target in sorted((final_edges - old_edges) | rerouted):
        routing_source = {} if {source, target} & adjustments.keys() else svg_edges
        group, route = new_edge(source, target, routing_source, retired, svg_nodes, area_of, panel_of)
        graph["children"].insert(insert_at, group)
        insert_at += 1
        routes[source + "->" + target] = route or "new dependency between unchanged positions"
    now_nodes = {g["attributes"]["id"].removeprefix("node-"): g for g in walk(layout) if g["attributes"].get("class") == "node"}
    now_edges = {tuple(title(g).split("->")): g for g in walk(layout) if g["attributes"].get("class") == "edge"}
    fail_if(now_nodes.keys() != after.keys() or now_edges.keys() != final_edges, "Migrated SVG inventory mismatch")
    expected_nodes = {key: shifted_node(baseline_svg_nodes[key], adjustments[key]["dx"], adjustments[key]["dy"])
                      if key in adjustments else baseline_svg_nodes[key] for key in after}
    expected_nodes = copy.deepcopy(expected_nodes)
    for key, lines in label_patches.items():
        texts = [part for part in walk(expected_nodes[key]) if part["tag"] == NS + "text"]
        for part, line in zip(texts, lines):
            part["text"] = line
    fail_if(any(now_nodes[key] != expected_nodes[key] for key in after), "A node changed beyond its reviewed label/offset")
    fail_if(any(geometry(now_nodes[key]) != geometry(baseline_svg_nodes[key]) for key in after),
            "This migration must preserve every surviving node position and size")
    fail_if(any(now_edges[key] != baseline_svg_edges[key] for key in (old_edges & final_edges) - rerouted), "An unrelated surviving edge changed")
    for klass in ("proof-area", "proof-panel"):
        previous = [g for g in walk(old_layout) if g["attributes"].get("class") == klass]
        current = [g for g in walk(layout) if g["attributes"].get("class") == klass]
        fail_if(previous != current, f"A {klass} frame changed")
    fail_if(layout["attributes"] != old_layout["attributes"], "Viewport changed")
    history = {"schema": 1, "date": spec["date"], "baseline": spec["baseline"],
               "beforeSha256": {name: digest(raw) for name, raw in original_bytes.items()},
               "oldMeta": json.loads(original_bytes[names[0]])["meta"],
               "nodes": [old[key] for key in sorted(retired | changed)],
               "sourceAuditContracts": {key: old_audit["activeContracts"][key] for key in sorted(retired | changed)},
               "decisions": {key: old_decisions["nodes"][key] for key in sorted(retired | changed)},
               "mathReferences": retired_references, "sourceEvidenceSupports": old_supports,
               "layoutAreas": old_areas, "removedGeometry": removed_geometry}
    fail_if(beneath(root, HISTORY).exists() or beneath(root, REPORT).exists(), "Migration history already exists; refuse duplicate application")
    outputs = {"blueprint/milestones.json": encoded(data), "blueprint/atomic/catalogue.json": encoded(catalogue),
               "blueprint/atomic/decisions.json": encoded(decisions), "blueprint/math-references.json": encoded(references),
               "blueprint/layout_areas.json": encoded(areas), "blueprint/frozen.json": encoded(builder.structure(data)),
               "blueprint/frozen_layout.json": encoded(layout), audit_name: encoded(audit), HISTORY: encoded(history)}
    report = {"schema": 1, "date": spec["date"], "baseline": spec["baseline"],
              "specSha256": digest(args.spec.read_bytes()), "patchSha256": digest(args.patches.read_bytes()),
              "reviewSha256": review_sha, "beforeCounts": counts(old), "afterCounts": counts(after),
              "retired": sorted(retired), "promoted": sorted(promoted), "changedContracts": sorted(changed),
              "removedEdges": [list(e) for e in sorted(old_edges - final_edges)],
              "addedEdges": [list(e) for e in sorted(final_edges - old_edges)],
              "redundantEdgesRemovedOnAffectedNodes": removed_redundant, "newEdgeRoutes": routes,
              "survivingNodeSubtreesUnchanged": not bool(adjustments or label_patches),
              "allSurvivingNodePositionsAndSizesUnchanged": True,
              "reviewedLabelTextChanges": label_patches,
              "survivingNodeSubtreesUnchangedExceptReviewedOffsets": True,
              "layoutAdjustments": adjustments,
              "reroutedExistingEdgesIncidentToAdjustedNodes": [list(edge) for edge in sorted(rerouted)],
              "unrelatedSurvivingEdgeSubtreesUnchanged": True,
              "panelAreaFramesAndViewportUnchanged": True,
              "survivingWitnessesAndStatusesUnchanged": True,
              "reviewedStatementScopeAndTerminologyChanges": spec["reviewedContractFields"],
              "allOtherSurvivingStatementsAndAssumptionsUnchanged": True,
              "conditionalHypothesisTextsUnchanged": True,
              "conditionalProducerRedirects": redirects,
              "validatorsUnchanged": untouched, "compilerRunByThisHelper": False,
              "validationBoundary": "Deterministic metadata/graph/geometry checks only; mathematical review and fresh Lean acceptance are separate."}
    fail_if(args.audit_key in audit, "Audit key already exists; preserve earlier reductions")
    audit[args.audit_key] = {"report": REPORT, "reviewBasis": review_basis,
                                          "history": HISTORY, "beforeCounts": counts(old), "afterCounts": counts(after)}
    outputs[audit_name] = encoded(audit)
    manifest = json.loads(original_bytes["blueprint/atomic/manifest.json"])
    manifest["preserved"][HISTORY.removeprefix("blueprint/")] = digest(outputs[HISTORY])
    fail_if(args.audit_key in manifest, "Manifest key already exists; preserve earlier reductions")
    manifest[args.audit_key] = {"date": spec["date"], "baseline": spec["baseline"],
        "history": HISTORY.removeprefix("blueprint/"), "report": REPORT.removeprefix("blueprint/"),
        "reviewBasis": review_basis, "beforeCounts": counts(old), "afterCounts": counts(after)}
    outputs["blueprint/atomic/manifest.json"] = encoded(manifest)
    lock = json.loads(original_bytes["blueprint/frozen.lock.json"])
    lock.update(nodes=len(after), edges=len(final_edges))
    lock["reason"] += " " + args.layout_note + " See " + REPORT + "."
    for name in ("frozen.json", "frozen_layout.json", "layout_areas.json"):
        lock["files"][name] = digest(outputs["blueprint/" + name])
    outputs["blueprint/frozen.lock.json"] = encoded(lock)
    report["outputSha256"] = {name: digest(raw) for name, raw in outputs.items()}
    outputs[REPORT] = encoded(report)
    for name, raw in original_bytes.items():
        fail_if(beneath(root, name).read_bytes() != raw, f"Concurrent metadata edit: {name}")
    for name, sha in untouched.items():
        fail_if(digest(beneath(root, name).read_bytes()) != sha, f"Validator/template changed: {name}")
    if args.write:
        for name, raw in outputs.items():
            path = beneath(root, name)
            path.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as file:
                file.write(raw)
                temporary = Path(file.name)
            temporary.replace(path)
    print(json.dumps({"written": args.write, "before": counts(old), "after": counts(after),
                      "changedContracts": len(changed), "removedEdges": len(old_edges - final_edges),
                      "addedEdges": len(final_edges - old_edges), "outputs": sorted(outputs)}, indent=2))


if __name__ == "__main__":
    main()
