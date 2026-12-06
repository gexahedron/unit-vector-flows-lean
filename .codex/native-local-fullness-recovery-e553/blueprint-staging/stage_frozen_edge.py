#!/usr/bin/env python3
"""Prepare exactly one reviewed dependency replacement, preserving frozen geometry."""
import argparse
import copy
import hashlib
import json
import math
from pathlib import Path

TARGET = "gluing-uniqueness--trine-local-fullness"
OLD = "local-index-gluing--trine-coherent-recovered-index-two"
NEW = "strip-gluing--trine-coherent-class-addition"
FILES = ("frozen.json", "frozen_layout.json", "frozen.lock.json")

def encode(x):
    return (json.dumps(x, ensure_ascii=False, indent=2) + "\n").encode()

def sha(b):
    return hashlib.sha256(b).hexdigest()

def walk(x):
    yield x
    for child in x["children"]:
        yield from walk(child)

def title(x):
    ts = [c["text"] for c in x["children"] if c["tag"].endswith("}title")]
    assert len(ts) == 1
    return ts[0]

def groups(x, kind):
    items = [n for n in walk(x) if n["attributes"].get("class") == kind]
    keyed = {title(n): n for n in items}
    assert len(items) == len(keyed)
    return keyed

def ellipse(node):
    shapes = [x for x in walk(node) if x["tag"].endswith("}ellipse")]
    assert len(shapes) == 1, "The reviewed edge endpoint is no longer an ellipse"
    a = shapes[0]["attributes"]
    v = [float(a[k]) for k in ("cx", "cy", "rx", "ry")]
    assert all(math.isfinite(z) for z in v) and min(v[2:]) > 0
    return v

def prepare(repo, reason):
    assert reason.strip()
    b = Path(repo) / "blueprint"
    raw = {name: (b / name).read_bytes() for name in (*FILES, "layout_areas.json")}
    inventory, layout, lock = [json.loads(raw[name]) for name in FILES]
    for name, digest in lock["files"].items():
        assert sha((b / name).read_bytes()) == digest, "Existing frozen lock is invalid"
    original_inventory = copy.deepcopy(inventory)
    original_layout = copy.deepcopy(layout)
    entries = [n for n in inventory["nodes"] if n["id"] == TARGET]
    assert len(entries) == 1
    needs = entries[0]["needs"]
    assert needs.count(OLD) == 1 and NEW not in needs
    needs[needs.index(OLD)] = NEW
    nodes_before = groups(layout, "node")
    edges_before = copy.deepcopy(groups(layout, "edge"))
    old_key, new_key = OLD + "->" + TARGET, NEW + "->" + TARGET
    assert old_key in edges_before and new_key not in edges_before
    edge = groups(layout, "edge")[old_key]
    sx, sy, rx, ry = ellipse(nodes_before[NEW])
    tx, ty, trx, try_ = ellipse(nodes_before[TARGET])
    dx, dy = tx - sx, ty - sy
    norm = math.hypot(dx, dy)
    assert norm > 0
    ux, uy = dx / norm, dy / norm
    sd = 1 / math.sqrt((ux / rx) ** 2 + (uy / ry) ** 2)
    td = 1 / math.sqrt((ux / trx) ** 2 + (uy / try_) ** 2)
    assert norm > sd + td + 12
    start = (sx + sd * ux, sy + sd * uy)
    tip = (tx - td * ux, ty - td * uy)
    end = (tip[0] - 6 * ux, tip[1] - 6 * uy)
    control = [(start[0] + f * (end[0] - start[0]),
                start[1] + f * (end[1] - start[1])) for f in (0.32, 0.68)]
    point = lambda p: f"{p[0]:.3f},{p[1]:.3f}"
    paths = [n for n in edge["children"] if n["tag"].endswith("}path")]
    arrows = [n for n in edge["children"] if n["tag"].endswith("}polygon")]
    titles = [n for n in edge["children"] if n["tag"].endswith("}title")]
    assert len(paths) == len(arrows) == len(titles) == 1
    paths[0]["attributes"]["d"] = "M" + point(start) + "C" + " ".join(
        point(p) for p in (*control, end))
    left = (end[0] - 2.7 * uy, end[1] + 2.7 * ux)
    right = (end[0] + 2.7 * uy, end[1] - 2.7 * ux)
    arrows[0]["attributes"]["points"] = " ".join(point(p) for p in (tip, left, right, tip))
    titles[0]["text"] = new_key
    edges_after = groups(layout, "edge")
    assert set(edges_after) == (set(edges_before) - {old_key}) | {new_key}
    assert groups(layout, "node") == groups(original_layout, "node"), "A node moved or changed"
    assert all(edges_after[k] == v for k, v in edges_before.items() if k != old_key)
    restored = copy.deepcopy(layout)
    # Reverse exactly the new edge and require the complete layout tree unchanged.
    def restore(x):
        for i, child in enumerate(x["children"]):
            if child["attributes"].get("class") == "edge" and title(child) == new_key:
                x["children"][i] = copy.deepcopy(edges_before[old_key])
            else:
                restore(child)
    restore(restored)
    assert restored == original_layout, "An unrelated frozen layout subtree changed"
    old_by_id = {n["id"]: n for n in original_inventory["nodes"]}
    new_by_id = {n["id"]: n for n in inventory["nodes"]}
    assert old_by_id.keys() == new_by_id.keys()
    for key in old_by_id:
        if key != TARGET:
            assert old_by_id[key] == new_by_id[key]
    restored_needs = list(new_by_id[TARGET]["needs"])
    restored_needs[restored_needs.index(NEW)] = OLD
    restored_node = {**new_by_id[TARGET], "needs": restored_needs}
    assert restored_node == old_by_id[TARGET]
    writes = {"blueprint/frozen.json": encode(inventory),
              "blueprint/frozen_layout.json": encode(layout)}
    revised_lock = copy.deepcopy(lock)
    revised_lock["reason"] += "\n\n" + reason
    revised_lock["nodes"] = len(inventory["nodes"])
    revised_lock["edges"] = sum(len(n["needs"]) for n in inventory["nodes"])
    assert revised_lock["nodes"] == lock["nodes"]
    assert revised_lock["edges"] == lock["edges"]
    for name in ("frozen.json", "frozen_layout.json"):
        revised_lock["files"][name] = sha(writes["blueprint/" + name])
    writes["blueprint/frozen.lock.json"] = encode(revised_lock)
    receipt = {
        "schema": "jain-first.native-local-fullness-frozen-edge-transition.v2-recovered",
        "removed": old_key, "added": new_key, "nodes": len(nodes_before),
        "edges": len(edges_after), "nodeSubtreesUnchanged": True,
        "unrelatedEdgeSubtreesUnchanged": True, "allOtherLayoutSubtreesUnchanged": True,
        "layoutAreasUnchanged": True, "reason": reason,
        "beforeSha256": {name: sha(body) for name, body in raw.items()},
        "afterSha256": {name.removeprefix("blueprint/"): sha(body) for name, body in writes.items()},
        "reconstruction": "New reviewed helper after temporary executor loss; no claim of byte identity with the earlier helper."
    }
    receipt["afterSha256"]["layout_areas.json"] = sha(raw["layout_areas.json"])
    return writes, receipt

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--reason", required=True)
    a = p.parse_args()
    writes, receipt = prepare(a.repo.resolve(), a.reason)
    a.output.mkdir(parents=True, exist_ok=False)
    for name, body in writes.items():
        dest = a.output / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(body)
    (a.output / "layout-transition.json").write_bytes(encode(receipt))
    print(json.dumps({"prepared": str(a.output), "nodes": receipt["nodes"], "edges": receipt["edges"]}))

