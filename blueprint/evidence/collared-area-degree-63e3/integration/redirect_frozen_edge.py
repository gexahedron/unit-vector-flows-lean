#!/usr/bin/env python3
"""Prepare one reviewed edge redirect while preserving every frozen node.

This changes no mathematical node/status record. Default mode is read-only.
Apply only after the accepted mathematical records and their mirrors are ready.
"""
import argparse
import copy
import hashlib
import json
import math
from pathlib import Path

NS = "{http://www.w3.org/2000/svg}"
SOURCE = "cylindrical-continuation-energy--collared-maslov"
OLD_TARGET = "cylindrical-continuation-energy--equal-end-area-degree"
NEW_TARGET = "cylindrical-comparison--actual-index-attachment"


def walk(node):
    yield node
    for child in node.get("children", []):
        yield from walk(child)


def title(node):
    return next((c["text"] for c in node.get("children", [])
                 if c["tag"] == NS + "title"), None)


def ellipse(node):
    shape = next(c for c in walk(node) if c["tag"] == NS + "ellipse")
    return tuple(float(shape["attributes"][k]) for k in ("cx", "cy", "rx", "ry"))


def redirect(layout):
    old = copy.deepcopy(layout)
    nodes = {n["attributes"]["id"].removeprefix("node-"): n
             for n in walk(layout) if n.get("attributes", {}).get("class") == "node"}
    edges = {title(n): n for n in walk(layout)
             if n.get("attributes", {}).get("class") == "edge"}
    old_name, new_name = SOURCE + "->" + OLD_TARGET, SOURCE + "->" + NEW_TARGET
    assert old_name in edges and new_name not in edges
    assert len(edges) == sum(n.get("attributes", {}).get("class") == "edge"
                             for n in walk(layout)), "Duplicate frozen edge title"
    a, b = ellipse(nodes[SOURCE]), ellipse(nodes[NEW_TARGET])
    dx, dy = b[0] - a[0], b[1] - a[1]
    length = math.hypot(dx, dy)
    ux, uy = dx / length, dy / length
    ra = 1 / math.hypot(dx / a[2], dy / a[3])
    rb = 1 / math.hypot(dx / b[2], dy / b[3])
    start = (a[0] + ra * dx, a[1] + ra * dy)
    tip = (b[0] - rb * dx, b[1] - rb * dy)
    end = (tip[0] - 5.5 * ux, tip[1] - 5.5 * uy)
    left = (end[0] - 1.925 * uy, end[1] + 1.925 * ux)
    right = (end[0] + 1.925 * uy, end[1] - 1.925 * ux)
    point = lambda p: f"{p[0]:.2f},{p[1]:.2f}"
    control = lambda t: (start[0] + t * (end[0] - start[0]),
                         start[1] + t * (end[1] - start[1]))
    replacement = copy.deepcopy(edges[old_name])
    replacement["attributes"].pop("transform", None)
    replacement["attributes"]["opacity"] = ".28"
    for child in replacement["children"]:
        if child["tag"] == NS + "title":
            child["text"] = new_name
        elif child["tag"] == NS + "path":
            child["attributes"] = {"fill": "none", "stroke": "#929da6",
                "stroke-width": "0.7",
                "d": f"M{point(start)}C{point(control(1/3))} {point(control(2/3))} {point(end)}"}
        elif child["tag"] == NS + "polygon":
            child["attributes"] = {"fill": "#929da6", "stroke": "#929da6",
                "stroke-width": "0.7", "points": " ".join(map(point, (left, tip, right, left)))}
        else:
            raise AssertionError("Unexpected edge shape")
    parents = [n for n in walk(layout) if edges[old_name] in n.get("children", [])]
    assert len(parents) == 1
    parent = parents[0]
    parent["children"][parent["children"].index(edges[old_name])] = replacement
    current_nodes = {n["attributes"]["id"].removeprefix("node-"): n
                     for n in walk(layout) if n.get("attributes", {}).get("class") == "node"}
    assert nodes == current_nodes
    current_edges = {title(n): n for n in walk(layout)
                     if n.get("attributes", {}).get("class") == "edge"}
    assert set(current_edges) == (set(edges) - {old_name}) | {new_name}
    assert all(current_edges[k] == v for k, v in edges.items() if k != old_name)
    # Replacing the sole new edge with its exact predecessor must recover every byte-level field.
    check = copy.deepcopy(layout)
    for n in walk(check):
        if n.get("attributes", {}).get("class") == "edge" and title(n) == new_name:
            n.clear()
            n.update(copy.deepcopy(edges[old_name]))
            break
    assert check == old, "An unrelated frozen layout field changed"
    return {"nodes_preserved": len(nodes), "edges_preserved": len(edges) - 1,
            "removed": old_name, "added": new_name, "new_edge": replacement}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("blueprint", type=Path)
    p.add_argument("--apply", action="store_true")
    args = p.parse_args()
    path = args.blueprint / "frozen_layout.json"
    layout = json.loads(path.read_text())
    report = redirect(layout)
    if args.apply:
        live = json.loads((args.blueprint / "milestones.json").read_text())
        expected = {d + "->" + n["id"] for n in live["nodes"] for d in n["needs"]}
        actual = {title(n) for n in walk(layout) if n.get("attributes", {}).get("class") == "edge"}
        assert actual == expected, "Mathematical prerequisite records are not ready"
        path.write_text(json.dumps(layout, ensure_ascii=False, indent=2) + "\n")
        report["written_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    else:
        report["read_only"] = True
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
