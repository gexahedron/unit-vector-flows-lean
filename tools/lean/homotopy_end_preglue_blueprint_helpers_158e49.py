#!/usr/bin/env python3
"""Pure native candidate utilities and scoped production-geometry adapter; no publisher."""
from __future__ import annotations
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from collections import Counter

REPO = "gexahedron/unit-vector-flows-lean"
HELPER = "tools/lean/homotopy_end_preglue_blueprint_helpers_158e49.py"
PROMOTION = "tools/lean/homotopy_end_preglue_promote_158e49.py"
BUILDER = "blueprint/build.py"
BUILDER_BLOB = "1bc256b7d383668c855748a0b674c34716f8972c"
REQUEST = "ci/lean/blueprint-candidates/homotopy-end-preglue-158e49.json"
PROOF_REFERENCE = "03e2ca015909fe867d0acea53cc67f34e4ad63a7"
PRODUCER_HEAD = "60d24de987276d04274800fdbd1a5b0e8ecc96b7"
MAIN_BASELINE = "844de0b8beaa113bbe1dacbf871737da4f50b42b"
TARGET = "continuation-homotopies--end-breaking-preglue"
REMOVED = {"continuation-analysis--parameter-fredholm", "continuation-analysis--parameter-universal-onto", "continuation-analysis--identity-face-regularity"}
ADDED = ["continuation-analysis--parameter-data", "cylindrical-test-curves--all-strip-regularity"]
REMOVED_IDS = {"edge-920f-d4dba0af18f23ad39364", "edge-920f-0c85e96630182e5ff38b", "edge-920f-6bc80ccaf59084114664"}
ADDED_IDS = {"edge-homotopy-158e49-0", "edge-homotopy-158e49-1"}
KEY = "homotopyEndBreakingPreglue158e49"
EV = "blueprint/evidence/homotopy-end-breaking-preglue-158e"
NEW = {EV + "/before-promotion.json", EV + "/acceptance.json"}
JSON_PATHS = (
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/decisions.json", "blueprint/frozen.json",
    "blueprint/frozen_layout.json", "blueprint/frozen.lock.json",
    "blueprint/evidence/complete-source-audit.json",
)
READMES = {"README.md", "blueprint/README.md"}
GENERATED = {"blueprint/index.html", "blueprint/dependency_graph.svg",
             "blueprint/archived.html", "blueprint/bundled.html", "blueprint/layout-audit.json"}
ALLOWED = set(JSON_PATHS) | READMES | NEW | {"blueprint/index.html", "blueprint/dependency_graph.svg", "blueprint/layout-audit.json"}
OWNED = {
    "JainFirst/Unconditional/HomotopyEndBreakingPreglue/Generic.lean": "3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488",
    "JainFirst/Unconditional/HomotopyEndBreakingPreglue/Main.lean": "61f49983c0d77abe830d67731d0c430496b3be3db20f0cfefc737c1e2ec0238e",
    "JainFirst/Unconditional/HomotopyEndBreakingPreglue/Audit.lean": "08aa196b4773ca8446a79ef8f7597dfd25e0c5d4470835e62192039425d44909",
}
PROTECTED = {
    "AGENTS.md", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "tools/lean/ci.py", "tools/lean/lean_gate.py",
    "blueprint/build.py", "blueprint/geometry.py", "blueprint/route_layout.py",
    "blueprint/arrow_geometry.py", "blueprint/template.html", "blueprint/archive_template.html",
    "blueprint/layout_areas.json", "blueprint/atomic/manifest.json",
    "blueprint/atomic/coverage.json", "blueprint/archived.json",
    "blueprint/math-references.json", "blueprint/pruning/manifest.json",
    "blueprint/atomic/before-milestones.json", "blueprint/atomic/before-math-references.json",
    "blueprint/archived.html", "blueprint/bundled.html",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf",
}
MAX_ARTIFACT = 63 * 1024 * 1024  # reserve ZIP-container overhead below64MiB
ROOT = Path.cwd().resolve()
OUT = Path(os.environ.get("RUNNER_TEMP", "/tmp")) / "homotopy-blueprint-candidate-158e49"
WORK = OUT / "work"
PAYLOAD = WORK / "payload"
ARTIFACT = OUT / "artifact"

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def dump(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()

def save(name, raw):
    p = PAYLOAD / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(raw)

def git(*args, env=None):
    p = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", *args],
                       cwd=ROOT, capture_output=True, env=env)
    require(p.returncode == 0, "Git read/check failed: " + p.stderr.decode(errors="replace")[:2000])
    return p.stdout

def paths(*args):
    return set(filter(None, git(*args, "-z").decode().split("\0")))

def changes():
    return paths("diff", "--name-only") | paths("ls-files", "--others", "--exclude-standard")

def run(label, command):
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, timeout=900)
    raw = result.stdout + result.stderr
    save("logs/" + label + ".log", raw)
    print("CANDIDATE_COMMAND " + json.dumps(command), flush=True)
    print(raw.decode(errors="replace"), end="", flush=True)
    require(result.returncode == 0, label + " failed")
    return raw

def graph_counts(data):
    return {"nodes": len(data["nodes"]), "edges": sum(len(n["needs"]) for n in data["nodes"]),
            "statuses": dict(Counter(n["status"] for n in data["nodes"]))}

def replace_target_routes(root, layout, data, areas):
    """Route only the two restored data edges with the unchanged common geometry.

    Existing cardinal lanes are reserved before the common Router searches.
    The full production validator then checks all curved lanes as well. No
    existing arrow, node, panel, area, viewport or drawing subtree is rewritten.
    """
    sys.path.insert(0, str(root / "blueprint"))
    import build
    import geometry
    import route_layout
    from arrow_geometry import HEAD_HEIGHT, HEAD_LENGTH, STYLE, path_d
    ns = "{http://www.w3.org/2000/svg}"
    svg = build.layout_element(layout)
    require(build.layout_data(svg) == layout, "Layout element conversion is not lossless")
    graph = svg.find(ns + "g")
    require(graph is not None, "Missing frozen graph")
    match = re.fullmatch(r"translate\(0 ([\d.]+)\)", graph.get("transform", ""))
    require(match is not None, "Unexpected frozen coordinate system")
    height = float(match.group(1))
    width = float(svg.get("viewBox").split()[2])
    nodes, obstacles = {}, []
    # These node/header obstacle bounds are the production route_edges bounds.
    for group in graph:
        if group.get("class") == "node":
            key = group.find(ns + "title").text
            e = group.find(".//" + ns + "ellipse")
            if e is not None:
                cx, cy, rx, ry = (float(e.get(k)) for k in ("cx", "cy", "rx", "ry"))
                box = (cx-rx, cy+height-ry, cx+rx, cy+height+ry)
            else:
                pts = [tuple(map(float, p.split(","))) for p in
                       group.find(".//" + ns + "polygon").get("points").split()]
                box = (min(p[0] for p in pts), min(p[1] for p in pts)+height,
                       max(p[0] for p in pts), max(p[1] for p in pts)+height)
            nodes[key] = box
            x0, y0, x1, y1 = box
            obstacles.append((key, (x0-5, y0-5, x1+5, y1+5)))
    for group in graph:
        if group.get("class") in ("proof-area", "proof-panel"):
            text, rect = group.find(ns + "text"), group.find(ns + "rect")
            x, y = float(text.get("x")), float(text.get("y"))+height
            area = group.get("class") == "proof-area"
            lw = min(float(rect.get("width"))-(56 if area else 36),
                     len(text.text)*float(text.get("font-size"))*.62)
            obstacles.append(("@"+group.get("id"),
                (x-4, y-(42 if area else 19), x+lw+4, y+(12 if area else 7))))
    require(not ADDED_IDS & {g.get("id") for g in graph}, "New edge ID already exists")
    removed = []
    for group in list(graph):
        if group.get("class") == "edge" and group.get("id") in REMOVED_IDS:
            require(group.find(ns + "title").text in {x+"->"+TARGET for x in REMOVED},
                    "Old edge ID has another endpoint")
            removed.append(group.get("id"))
            graph.remove(group)
    require(set(removed) == REMOVED_IDS and len(removed) == 3, "Wrong incoming edges removed")
    router = route_layout.Router(width, height, obstacles)
    reserved = 0
    for edge in geometry._read_svg(svg)["edge"]:
        for kind, pts in edge["primitives"]:
            if kind == "L" and (abs(pts[0][0]-pts[1][0]) < 1e-6
                                 or abs(pts[0][1]-pts[1][1]) < 1e-6):
                require(router.can_reserve(pts), "Existing lane conflict: " + edge["title"])
                router.reserve(pts)
                reserved += 1
    panel_of = {k:p["id"] for a in areas["areas"] for p in a["panels"] for k in p["nodeIds"]}
    added = []
    for i, source in enumerate(ADDED):
        start = router.port(source, nodes[source], south=True)
        router.reserve(start[1])
        end = router.port(TARGET, nodes[TARGET], south=False)
        router.reserve(end[1][::-1])
        middle = router.search(start[0], end[0])
        require(middle is not None, "Common production router found no route: " + source)
        router.reserve(middle)
        points = route_layout.compact(start[1] + middle + end[1][::-1])
        tip = points[-1]
        dx, dy = end[2]
        base = (tip[0]+dx*HEAD_LENGTH, tip[1]+dy*HEAD_LENGTH)
        triangle = [(base[0]-dy*HEAD_HEIGHT/2, base[1]+dx*HEAD_HEIGHT/2), tip,
                    (base[0]+dy*HEAD_HEIGHT/2, base[1]-dx*HEAD_HEIGHT/2)]
        g = ET.Element(ns+"g", {"id":f"edge-homotopy-158e49-{i}", "class":"edge",
            "opacity":".72" if panel_of[source] == panel_of[TARGET] else ".28",
            "data-obstacle-routed":"true", "data-arrow-geometry":STYLE,
            "data-direction-separated":"true"})
        ET.SubElement(g, ns+"title").text = source+"->"+TARGET
        ET.SubElement(g, ns+"path", {"fill":"none", "stroke":"#8c98a2",
            "stroke-width":"0.7", "stroke-linejoin":"round",
            "d":path_d(points, y_offset=-height)})
        ET.SubElement(g, ns+"polygon", {"fill":"#8c98a2", "stroke":"#8c98a2",
            "stroke-width":"0.7",
            "points":" ".join(f"{x:.3f},{y-height:.3f}" for x,y in triangle)})
        graph.append(g)
        added.append({"element":build.layout_data(g), "points":points})
    updated = build.layout_data(svg)
    require(layout_without_edges(updated, ADDED_IDS) == layout_without_edges(layout, REMOVED_IDS),
            "Scoped routing changed surviving drawing objects")
    report = geometry.assert_geometry(svg, data, areas)
    require(not report["issues"] and report["counts"]["edges"] == 1696,
            "Full production geometry validation failed")
    return updated, {"reservedExistingStraightPrimitives":reserved,
        "addedRoutes":added, "fullProductionGeometryReport":report,
        "commonBuilderChanged":False, "survivingDrawingObjectsUnchanged":True}

def except_key(mapping, key):
    return {k: v for k, v in mapping.items() if k != key}

def record_map(data):
    result = {n["id"]: n for n in data["nodes"]}
    require(len(result) == len(data["nodes"]), "Duplicate node")
    return result

def layout_without_edges(tree, ids):
    result = copy.deepcopy(tree)
    removed = []
    def walk(item):
        kept = []
        for child in item["children"]:
            attrs = child["attributes"]
            if attrs.get("class") == "edge" and attrs.get("id") in ids:
                removed.append(attrs["id"])
            else:
                walk(child)
                kept.append(child)
        item["children"] = kept
    walk(result)
    require(set(removed) == ids and len(removed) == len(ids), "Wrong frozen edge removal")
    return result

def svg_parts(raw):
    tree = ET.fromstring(raw)
    nodes, edges = {}, {}
    geometry_keys = {"x", "y", "cx", "cy", "rx", "ry", "r", "width", "height",
                     "points", "d", "transform", "text-anchor", "font-size", "font-family"}
    for e in tree.iter():
        if e.get("class") == "edge":
            edges[e.attrib["id"]] = ET.tostring(e)
        if e.get("class") == "node":
            nodes[e.attrib["id"]] = [
                (c.tag, {k: v for k, v in c.attrib.items() if k in geometry_keys}) for c in e.iter()]
    return nodes, edges

def preserve(before, after, before_svg, after_svg):
    old = before["blueprint/milestones.json"]
    new = after["blueprint/milestones.json"]
    before_counts = graph_counts(old)
    expected_counts = copy.deepcopy(before_counts)
    require(expected_counts["statuses"].get("open", 0) > 0, "No original open action")
    expected_counts["edges"] -= 1
    expected_counts["statuses"]["open"] -= 1
    expected_counts["statuses"]["proved"] = expected_counts["statuses"].get("proved", 0) + 1
    if expected_counts["statuses"]["open"] == 0:
        del expected_counts["statuses"]["open"]
    require(graph_counts(new) == expected_counts, "Candidate is not exactly one promotion and a three-to-two prerequisite correction")
    require(before_counts == {"nodes":688, "edges":1697,
                "statuses":{"proved":605, "open":79, "conditional":4}}, "Unexpected reviewed-main counts")
    om, nm = record_map(old), record_map(new)
    require([n["id"] for n in old["nodes"]] == [n["id"] for n in new["nodes"]], "Node ordering changed")
    require(except_key(om, TARGET) == except_key(nm, TARGET), "Other action records changed")
    require(except_key(old, "nodes") == except_key(new, "nodes"), "Graph metadata changed")
    target_before, target_after = om[TARGET], nm[TARGET]
    require(target_before["status"] == "open" and target_after["status"] == "proved", "Wrong promotion")
    require(set(target_before["needs"]) == REMOVED and target_after["needs"] == ADDED, "Wrong prerequisites")
    require(all(om[x]["status"] == nm[x]["status"] == "proved" for x in ADDED), "Added prerequisite is not already active and Proved")
    require(set(target_before) == set(target_after), "Target fields changed")
    require({k:v for k,v in target_before.items() if k not in {"status","needs","files","evidence"}}
            == {k:v for k,v in target_after.items() if k not in {"status","needs","files","evidence"}},
            "Original target statement/assumptions changed")
    require(target_after["files"] == target_before["files"] + list(OWNED), "Wrong new source references")
    oc, nc = before["blueprint/atomic/catalogue.json"], after["blueprint/atomic/catalogue.json"]
    require(except_key(oc, "nodes") == except_key(nc, "nodes"), "Catalogue metadata changed")
    require([n["id"] for n in oc["nodes"]] == [n["id"] for n in nc["nodes"]], "Catalogue order changed")
    require(except_key(record_map(oc), TARGET) == except_key(record_map(nc), TARGET), "Other catalogue records changed")
    require(record_map(nc)[TARGET] == target_after, "Catalogue target differs")
    od, nd = before["blueprint/atomic/decisions.json"], after["blueprint/atomic/decisions.json"]
    require(except_key(od, "nodes") == except_key(nd, "nodes"), "Decision metadata changed")
    require(except_key(od["nodes"], TARGET) == except_key(nd["nodes"], TARGET), "Other decisions changed")
    require(except_key(od["nodes"][TARGET], "reason") == except_key(nd["nodes"][TARGET], "reason")
            and nd["nodes"][TARGET]["reason"].startswith(od["nodes"][TARGET]["reason"]), "Decision ancestry changed")
    of, nf = before["blueprint/frozen.json"], after["blueprint/frozen.json"]
    expected = copy.deepcopy(of)
    next(n for n in expected["nodes"] if n["id"] == TARGET)["needs"] = target_after["needs"]
    require(nf == expected, "Other frozen structural fields changed")
    require(layout_without_edges(after["blueprint/frozen_layout.json"], ADDED_IDS)
            == layout_without_edges(before["blueprint/frozen_layout.json"], REMOVED_IDS),
            "Frozen geometry, panels, or surviving edge objects changed")
    ol, nl = before["blueprint/frozen.lock.json"], after["blueprint/frozen.lock.json"]
    expected_lock = copy.deepcopy(ol)
    expected_lock["edges"] = expected_counts["edges"]
    expected_lock["reason"] = nl["reason"]
    require(nl["reason"].startswith(ol["reason"]) and len(nl["reason"]) > len(ol["reason"]), "Lock reason lost")
    for p in ("frozen.json", "frozen_layout.json"):
        expected_lock["files"][p] = sha((ROOT / "blueprint" / p).read_bytes())
    require(nl == expected_lock, "Other lock fields changed")
    oa, na = before["blueprint/evidence/complete-source-audit.json"], after["blueprint/evidence/complete-source-audit.json"]
    require(except_key(oa["activeContracts"], TARGET) == except_key(na["activeContracts"], TARGET),
            "Other source-audit contracts changed")
    for path, digest in oa["sourceSha256"].items():
        require(na["sourceSha256"].get(path) == digest, "Prior source-audit hash changed")
    require(set(na["sourceSha256"]) - set(oa["sourceSha256"]) <= set(OWNED), "Unrelated source-audit addition")
    for path, digest in OWNED.items():
        require(na["sourceSha256"].get(path) == digest, "Owned source-audit binding missing")
    for path, digest in oa["reviewFiles"].items():
        require(na["reviewFiles"].get(path) == digest, "Prior review-file fingerprint changed")
    allowed_audit = {"activeContracts","sourceSha256","activeNodeCount","activeEdgeCount","statusCounts","reviewFiles",KEY}
    require({k:v for k,v in oa.items() if k not in allowed_audit}
            == {k:v for k,v in na.items() if k not in allowed_audit}, "Unrelated source-audit metadata changed")
    bn, be = svg_parts(before_svg)
    an, ae = svg_parts(after_svg)
    require(an == bn and len(an) == before_counts["nodes"], "Rendered node geometry changed")
    require(set(be) - set(ae) == REMOVED_IDS and set(ae) - set(be) == ADDED_IDS, "Wrong rendered edge replacement")
    require({k:v for k,v in ae.items() if k not in ADDED_IDS}
            == {k:v for k,v in be.items() if k not in REMOVED_IDS}, "Rendered surviving arrows changed")
    geometry_report = json.loads((ROOT / "blueprint/layout-audit.json").read_text())
    require(not geometry_report["issues"] and not geometry_report["issue_counts"], "Actual geometry has issues")
    require(geometry_report["counts"]["nodes"] == 688 and geometry_report["counts"]["edges"] == 1696,
            "Actual geometry inventory differs")
    require(geometry_report["files"] == {
        "milestones.json":sha((ROOT / "blueprint/milestones.json").read_bytes()),
        "layout_areas.json":sha((ROOT / "blueprint/layout_areas.json").read_bytes()),
        "dependency_graph.svg":sha(after_svg)}, "Actual geometry output binding differs")
    def ready(records):
        return sorted(k for k, n in records.items()
                      if n["status"] == "open" and all(records[x]["status"] == "proved" for x in n["needs"]))
    consumers = {dep: sorted(k for k,n in nm.items() if dep in n["needs"]) for dep in REMOVED}
    for dep, current in consumers.items():
        require(current == sorted(k for k,n in om.items() if k != TARGET and dep in n["needs"]),
                "Other analytic consumers changed")
    return {"counts_before": before_counts, "counts_after": graph_counts(new),
            "other_action_records_unchanged": before_counts["nodes"] - 1,
            "frozen_node_geometry_unchanged": before_counts["nodes"],
            "open_frontier_before": ready(om), "open_frontier_after": ready(nm),
            "preserved_other_consumers": consumers,
            "surviving_rendered_edges_unchanged": len(ae) - len(ADDED_IDS), "removed_edge_ids": sorted(REMOVED_IDS), "added_edge_ids": sorted(ADDED_IDS),
            "removed_prerequisites": sorted(REMOVED), "added_proved_data_prerequisites": ADDED, "target_statement_assumptions_unchanged": True,
            "prior_source_audit_hashes_unchanged": len(oa["sourceSha256"]),
            "prior_source_audit_contracts_unchanged": len(oa["activeContracts"]) - 1,
            "actual_geometry_report":geometry_report}

