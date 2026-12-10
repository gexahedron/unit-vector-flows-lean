#!/usr/bin/env python3
"""Reroute two reviewed carrier arrows after the unchanged blueprint migration.

The node offset remains exactly (0, 691.92).  This changes only the path and
arrow polygon of two already existing dependency groups, and writes an audit.
It does not change the graph, any node, a panel, or the viewport.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
from pathlib import Path


NS = "{http://www.w3.org/2000/svg}"
CARRIER = "continuation-maps--breaking-carrier-finite"
CORRIDORS = {
    "continuation-analysis--endpoint-compactness": -3918.0,
    "continuation-maps--index-zero-single-level": -4130.0,
}
EXPECTED = {
    CARRIER: (10510.62, -4070.14, 117.8, 37.93),
    "continuation-analysis--endpoint-compactness": (7857.70, -3980.93, 99.24, 27.32),
    "continuation-maps--index-zero-single-level": (9817.60, -4188.99, 99.77, 37.93),
}


def walk(x):
    yield x
    for child in x.get("children", []):
        yield from walk(child)


def title(x):
    return next(c["text"] for c in x["children"] if c["tag"] == NS + "title")


def geometry(node):
    assert not node["attributes"].get("transform"), "Unexpected node transform"
    parts = list(walk(node))
    oval = next((p for p in parts if p["tag"] == NS + "ellipse"), None)
    if oval is not None:
        return tuple(float(oval["attributes"][k]) for k in ("cx", "cy", "rx", "ry"))
    polygon = next(p for p in parts if p["tag"] == NS + "polygon")
    points = [tuple(map(float, p.split(","))) for p in polygon["attributes"]["points"].split()]
    xs, ys = zip(*points)
    return ((min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2,
            (max(xs) - min(xs)) / 2, (max(ys) - min(ys)) / 2)


def intersects_box(a, b, box, padding=1.0):
    """Exact segment/axis-aligned-box clipping, with a one-point clearance."""
    x, y, rx, ry = box
    lower, upper = (x - rx - padding, y - ry - padding), (x + rx + padding, y + ry + padding)
    start, end = 0.0, 1.0
    for j in (0, 1):
        d = b[j] - a[j]
        if abs(d) < 1e-12:
            if not lower[j] <= a[j] <= upper[j]:
                return False
        else:
            lo, hi = sorted(((lower[j] - a[j]) / d, (upper[j] - a[j]) / d))
            start, end = max(start, lo), min(end, hi)
            if start > end:
                return False
    return True


def helper_straight_path(source, target):
    """The unchanged migration helper's exact fallback path and endpoints."""
    sx, sy, rx, ry = source
    tx, ty, qx, qy = target
    length = math.hypot(tx - sx, ty - sy)
    ux, uy = (tx - sx) / length, (ty - sy) / length
    sr = 1 / math.sqrt((ux / rx) ** 2 + (uy / ry) ** 2)
    tr = 1 / math.sqrt((ux / qx) ** 2 + (uy / qy) ** 2)
    p0 = (sx + ux * sr, sy + uy * sr)
    tip = (tx - ux * tr, ty - uy * tr)
    p1 = (tip[0] - ux * 6, tip[1] - uy * 6)
    d = (f"M{p0[0]:.6f},{p0[1]:.6f} C{p0[0] + (p1[0] - p0[0])/3:.6f},{p0[1] + (p1[1] - p0[1])/3:.6f} "
         f"{p0[0] + 2*(p1[0] - p0[0])/3:.6f},{p0[1] + 2*(p1[1] - p0[1])/3:.6f} {p1[0]:.6f},{p1[1]:.6f}")
    return d, p0, p1


def reroute_carrier_incoming(root: Path, audit_path: Path | None = None):
    layout = root / "blueprint/frozen_layout.json"
    original_bytes = layout.read_bytes()
    tree = json.loads(original_bytes)
    before = copy.deepcopy(tree)
    groups = list(walk(tree))
    nodes = {title(g): g for g in groups if g["attributes"].get("class") == "node"}
    edges = {title(g): g for g in groups if g["attributes"].get("class") == "edge"}
    boxes = {name: geometry(node) for name, node in nodes.items()}
    for name, expected in EXPECTED.items():
        assert all(abs(a - b) < 1e-7 for a, b in zip(boxes[name], expected)), (name, boxes[name])
    root_attrs = copy.deepcopy(tree["attributes"])
    width, height = map(float, root_attrs["viewBox"].split()[2:])
    reports, restoration = [], []
    for source, corridor in CORRIDORS.items():
        key = source + "->" + CARRIER
        edge = edges[key]
        assert not edge["attributes"].get("transform"), "Unexpected edge transform"
        path = next(x for x in edge["children"] if x["tag"] == NS + "path")
        arrow = next(x for x in edge["children"] if x["tag"] == NS + "polygon")
        previous_d, previous_arrow = path["attributes"]["d"], arrow["attributes"]["points"]
        expected_d, old_start, old_end = helper_straight_path(boxes[source], boxes[CARRIER])
        assert previous_d == expected_d, ("Unexpected existing route", key)
        sx, sy, _, sry = boxes[source]
        tx, ty, _, try_ = boxes[CARRIER]
        from_below = corridor > ty
        tip = (tx, ty + try_ if from_below else ty - try_)
        base = (tx, tip[1] + 6 if from_below else tip[1] - 6)
        points = [(sx, sy + sry), (sx, corridor), (tx, corridor), base]
        arrow_points = [tip, (base[0] - 2, base[1]), (base[0] + 2, base[1]), tip]
        checked_segments = list(zip(points, points[1:])) + list(zip(arrow_points, arrow_points[1:]))
        hits = [name for name, box in boxes.items() if name not in (source, CARRIER)
                and any(intersects_box(a, b, box) for a, b in checked_segments)]
        assert not hits, ("New route intersects surviving node bounding box", key, hits)
        assert all(0 <= x <= width and -height <= y <= 0 for x, y in points + arrow_points)
        new_d = "M" + " L".join(f"{x:.6f},{y:.6f}" for x, y in points)
        new_arrow = " ".join(f"{x:.6f},{y:.6f}" for x, y in arrow_points)
        path["attributes"]["d"], arrow["attributes"]["points"] = new_d, new_arrow
        restoration.append((key, previous_d, previous_arrow))
        old_hits = [name for name, box in boxes.items() if name not in (source, CARRIER)
                    and intersects_box(old_start, old_end, box, padding=0)]
        reports.append({"edge": key, "svgGroupId": edge["attributes"]["id"],
                        "priorD": previous_d, "newD": new_d,
                        "priorArrow": previous_arrow, "newArrow": new_arrow,
                        "waypoints": points, "priorBoundingBoxIntersections": old_hits,
                        "newBoundingBoxIntersections": hits})
    restored = copy.deepcopy(tree)
    restored_edges = {title(g): g for g in walk(restored) if g["attributes"].get("class") == "edge"}
    for key, old_d, old_arrow in restoration:
        group = restored_edges[key]
        next(x for x in group["children"] if x["tag"] == NS + "path")["attributes"]["d"] = old_d
        next(x for x in group["children"] if x["tag"] == NS + "polygon")["attributes"]["points"] = old_arrow
    assert restored == before, "A field outside the four reviewed attributes changed"
    assert tree["attributes"] == root_attrs
    result_bytes = (json.dumps(tree, indent=2, ensure_ascii=False) + "\n").encode()
    audit = {"status": "pass", "nodeCount": len(nodes), "edgeCount": len(edges),
             "carrierOffset": {"dx": 0, "dy": 691.92}, "carrierGeometry": boxes[CARRIER],
             "viewport": root_attrs, "changedEdgeCount": 2, "changedAttributes": ["path.d", "polygon.points"],
             "scope": "Only the two replacement polylines and their arrowheads are checked against every other surviving node's bounding box with one point of clearance. Existing inherited paths, edge/edge crossings, and panel-border crossings are not claimed absent.",
             "allOtherTreeFieldsExact": True, "dependencyEdgesUnchanged": True,
             "beforeSha256": hashlib.sha256(original_bytes).hexdigest(),
             "afterSha256": hashlib.sha256(result_bytes).hexdigest(), "routes": reports}
    layout.write_bytes(result_bytes)
    if audit_path is None:
        audit_path = root / "blueprint/evidence/proof-reduction-abd9/live-main-carrier-route-audit.json"
    audit_path.parent.mkdir(parents=True, exist_ok=True)
    audit_path.write_text(json.dumps(audit, indent=2) + "\n")
    return audit


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("--audit", type=Path)
    args = parser.parse_args()
    result = reroute_carrier_incoming(args.root, args.audit)
    print(json.dumps({k: result[k] for k in ("status", "nodeCount", "edgeCount", "changedEdgeCount", "afterSha256")}))
