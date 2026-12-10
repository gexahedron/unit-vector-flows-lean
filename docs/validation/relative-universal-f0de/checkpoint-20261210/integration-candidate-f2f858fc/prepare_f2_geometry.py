"""Derive an inactive, exact local geometry replay after peer action pruning."""

from __future__ import annotations

import copy
import hashlib
import json
import re
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE = "f2f858fc694796e90d930def19daf7d940044472"
TREE = "f1f2aa4ced0610c58010b73f83074ab2c2ea41a1"
TARGET = "continuation-analysis--parameter-universal-onto"
FREDHOLM = "continuation-analysis--parameter-fredholm"
OLD_PARENT = "continuation-analysis--parameter-regularity"
NEW_EDGE = FREDHOLM + "->" + TARGET
REFERENCE = ROOT.parent / "blueprint-publication-candidate/reference/reference-d855-local-objects.json"
EXPECTED_REFERENCE = "f82bbda253fbc1d7300924fe99d84ca24cd51eb5d62993b8c95e0068b42cd865"


def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def groups(layout):
    nodes, edges, parents = {}, {}, {}

    def walk(element, transforms):
        attributes = element.get("attributes", {})
        next_transforms = transforms + ([attributes["transform"]] if "transform" in attributes else [])
        kind = attributes.get("class")
        if kind in {"node", "edge"}:
            key = next(child["text"] for child in element["children"]
                       if child["tag"].split("}")[-1] == "title")
            destination = nodes if kind == "node" else edges
            assert key not in destination
            destination[key] = element
            parents[key] = transforms
        for child in element.get("children", []):
            walk(child, next_transforms)

    walk(layout, [])
    return nodes, edges, parents


def sole_path(element):
    found = [child for child in element["children"] if child["tag"].split("}")[-1] == "path"]
    assert len(found) == 1
    return found[0]


def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    out = ROOT / "evidence/f2/geometry"
    out.mkdir(exist_ok=True)
    reference_raw = REFERENCE.read_bytes()
    assert digest(reference_raw) == EXPECTED_REFERENCE
    reference = json.loads(reference_raw)
    original_capsule = reference["replay_capsule"]
    source = ROOT / "evidence/f2/blueprint"
    layout_raw = (source / "frozen_layout.json").read_bytes()
    assert digest(layout_raw) == "2481846d3346eb3985721c6502d25633db0e5fbc1f617402a9762a1838e21f16"
    layout = json.loads(layout_raw)
    assert encode(layout) == layout_raw, "Preserve the baseline's exact JSON formatting"
    metadata = json.loads((source / "milestones.json").read_text())
    actions = {node["id"]: node for node in metadata["nodes"]}
    assert TARGET in actions and OLD_PARENT not in actions
    assert actions[TARGET] == reference["target"]
    nodes, edges, parents = groups(layout)
    assert len(nodes) == 733 and len(edges) == 1875
    for key in (TARGET, FREDHOLM):
        assert nodes[key] == reference["node_groups"][key]
    incident = {key: value for key, value in edges.items() if TARGET in key.split("->")}
    incoming = {key for key in incident if key.endswith("->" + TARGET)}
    outgoing = {key for key in incident if key.startswith(TARGET + "->")}
    assert len(incoming) == 3 and len(outgoing) == 5
    assert len(incident) == 8 and NEW_EDGE not in edges
    assert all(OLD_PARENT not in key.split("->") for key in edges)
    replacements = {}
    for key in incoming:
        assert edges[key] == reference["incident_edge_groups"][key]
        replacements[key] = copy.deepcopy(original_capsule["edge_replacements"][key])

    old_key = TARGET + "->" + OLD_PARENT
    original_outgoing = reference["incident_edge_groups"][old_key]
    repaired_outgoing = original_capsule["edge_replacements"][old_key]
    transform = original_outgoing["attributes"]["transform"]
    match = re.fullmatch(r"translate\(([-\d.]+) ([-\d.]+)\)", transform)
    assert match
    offset = tuple(Decimal(value) for value in match.groups())
    number = re.compile(r"[-+]?(?:\d+(?:\.\d*)?|\.\d+)")
    old_path = sole_path(original_outgoing)["attributes"]["d"]
    repaired_path = sole_path(repaired_outgoing)["attributes"]["d"]
    old_numbers = [Decimal(value) for value in number.findall(old_path)]
    repaired_numbers = [Decimal(value) for value in number.findall(repaired_path)]
    assert len(old_numbers) == len(repaired_numbers) == 8
    deltas = [after - before for before, after in zip(old_numbers, repaired_numbers)]
    assert deltas == [0, 12, 0, 12, 0, 0, 0, 0]
    transitions = []
    for key in sorted(outgoing):
        before = edges[key]
        assert "transform" not in before["attributes"]
        assert parents[key] == parents[TARGET] == parents[FREDHOLM]
        before_path = sole_path(before)["attributes"]["d"]
        matches = list(number.finditer(before_path))
        assert len(matches) > 8
        assert before_path.startswith("M ")
        assert before_path[matches[1].end():matches[2].start()] == " C "
        assert before_path[matches[7].end():].startswith(" L ")
        for index, token in enumerate(matches[:8]):
            assert Decimal(token.group()) == old_numbers[index] + offset[index % 2]
        after_path = before_path
        for index in (3, 1):
            token = matches[index]
            after_path = (after_path[:token.start()] +
                          format(Decimal(token.group()) + deltas[index], ".6f") +
                          after_path[token.end():])
        after_matches = list(number.finditer(after_path))
        assert after_path[after_matches[7].end():] == before_path[matches[7].end():]
        after = copy.deepcopy(before)
        sole_path(after)["attributes"]["d"] = after_path
        reverse = copy.deepcopy(after)
        sole_path(reverse)["attributes"]["d"] = before_path
        assert reverse == before
        replacements[key] = after
        transitions.append({
            "edge": key,
            "changes": "Only M.y and the first C control-point y increase by 12",
            "before_path": before_path,
            "after_path": after_path,
            "peer_composed_suffix_sha256": digest(before_path[matches[7].end():].encode()),
            "all_other_attributes_children_and_arrowhead_unchanged": True,
        })

    new_edge = copy.deepcopy(original_capsule["new_edges"][NEW_EDGE])
    new_edge["attributes"]["id"] = "edge-relative-universal-geometric-fredholm-f0de-f2"
    capsule = {
        "schema": "relative-universal-reviewed-local-geometry-f0de/v1",
        "baseline": {"commit": BASE, "tree": TREE},
        "action": TARGET,
        "fredholm": FREDHOLM,
        "proof_acceptance": False,
        "scope": "Inactive local replay; preserves all current peer pruning and composed routes",
        "historical_reference": {
            "commit": "3278820b8d22a12daf991cc7aef7303696b3ac4b",
            "path": "docs/validation/relative-universal-f0de/checkpoint-20261210/integration-candidate-f37fedbb/reference-d855-local-objects.json",
            "sha256": EXPECTED_REFERENCE,
        },
        "node_groups": {key: nodes[key] for key in (TARGET, FREDHOLM)},
        "incident_edge_groups": incident,
        "replay_capsule": {
            "status": "INACTIVE: awaits independent geometry review and actual accepted proof",
            "base_commit": BASE,
            "base_tree": TREE,
            "node_replacements": copy.deepcopy(original_capsule["node_replacements"]),
            "edge_replacements": replacements,
            "new_edges": {NEW_EDGE: new_edge},
            "expected_counts": {"nodes_before": 733, "nodes_after": 733,
                                "edges_before": 1875, "edges_after": 1876,
                                "other_node_groups_unchanged": 732,
                                "nonincident_edge_groups_unchanged": 1867},
        },
        "outgoing_derivation": {"old_translation": [str(value) for value in offset],
                                "local_coordinate_delta": [str(value) for value in deltas],
                                "transitions": transitions},
    }
    candidate = copy.deepcopy(layout)
    counts = {"nodes": 0, "edges": 0, "inserted": 0}

    def replace(element):
        for index, child in enumerate(element.get("children", [])):
            kind = child.get("attributes", {}).get("class")
            title = next((c.get("text") for c in child.get("children", [])
                          if c["tag"].split("}")[-1] == "title"), None)
            if kind == "node" and title == TARGET:
                element["children"][index] = copy.deepcopy(capsule["replay_capsule"]["node_replacements"][TARGET])
                counts["nodes"] += 1
            elif kind == "edge" and title in incident:
                element["children"][index] = copy.deepcopy(replacements[title])
                counts["edges"] += 1
            else:
                replace(child)

    def insert(element, transforms):
        if counts["inserted"]:
            return
        attributes = element.get("attributes", {})
        next_transforms = transforms + ([attributes["transform"]] if "transform" in attributes else [])
        for index, child in enumerate(element.get("children", [])):
            if child.get("attributes", {}).get("class") == "node":
                assert next_transforms == parents[TARGET]
                element["children"].insert(index, copy.deepcopy(new_edge))
                counts["inserted"] += 1
                return
        for child in element.get("children", []):
            insert(child, next_transforms)

    replace(candidate)
    insert(candidate, [])
    assert counts == {"nodes": 1, "edges": 8, "inserted": 1}
    after_nodes, after_edges, _ = groups(candidate)
    assert set(after_nodes) == set(nodes)
    assert set(after_edges) == set(edges) | {NEW_EDGE}
    assert all(after_nodes[key] == value for key, value in nodes.items() if key != TARGET)
    assert all(after_edges[key] == value for key, value in edges.items() if key not in incident)
    inverse = copy.deepcopy(candidate)

    def undo(element):
        children = []
        for child in element.get("children", []):
            kind = child.get("attributes", {}).get("class")
            title = next((c.get("text") for c in child.get("children", [])
                          if c["tag"].split("}")[-1] == "title"), None)
            if kind == "edge" and title == NEW_EDGE:
                continue
            if kind == "node" and title == TARGET:
                child = copy.deepcopy(nodes[TARGET])
            elif kind == "edge" and title in incident:
                child = copy.deepcopy(edges[title])
            else:
                undo(child)
            children.append(child)
        element["children"] = children

    undo(inverse)
    assert encode(inverse) == layout_raw
    identifiers = []

    def collect(element):
        if identifier := element.get("attributes", {}).get("id"):
            identifiers.append(identifier)
        for child in element.get("children", []):
            collect(child)

    collect(candidate)
    assert len(identifiers) == len(set(identifiers))
    capsule_raw = encode(capsule)
    (out / "local-geometry-f2.json").write_bytes(capsule_raw)
    report = {"schema": "relative-universal-f2-local-geometry-derivation/v1",
              "baseline": capsule["baseline"], "proof_acceptance": False,
              "live_blueprint_modified": False, "ordinary_builder_run": False,
              "historical_reference_sha256": EXPECTED_REFERENCE,
              "baseline_layout_sha256": digest(layout_raw),
              "capsule_sha256": digest(capsule_raw), "capsule_bytes": len(capsule_raw),
              "recipe_sha256": digest(Path(__file__).read_bytes()),
              "changes": counts, "preservation": capsule["replay_capsule"]["expected_counts"],
              "inverse_recovers_complete_baseline_bytes_and_order": True,
              "all_svg_ids_unique": True, "removed_parent_stays_absent": True,
              "all_five_peer_composed_outgoing_suffixes_preserved_exactly": True,
              "coordinate_frame": "Existing translate(7235.6480 -3467.5680) is transported into the common graph frame; only the two reviewed source-near y coordinates change."}
    report_raw = encode(report)
    (out / "derivation.json").write_bytes(report_raw)
    print(json.dumps(report, indent=2))
    print("REPORT_SHA256", digest(report_raw))


if __name__ == "__main__":
    main()
