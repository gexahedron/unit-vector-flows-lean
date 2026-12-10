"""Reconstruct one reviewed INACTIVE blueprint proposal in a new directory.

Reads immutable Git objects and the complete delta capsule. Does not modify the
checkout or run Lean, alter statuses in the live graph, or invoke the builder.
"""
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

if not __debug__:
    raise RuntimeError("Verification requires Python assertions; do not use -O")

FILES = {"milestones.json", "frozen.json", "frozen_layout.json", "frozen.lock.json",
         "layout_areas.json", "atomic/catalogue.json"}
TARGET = "continuation-analysis--parameter-universal-onto"
FREDHOLM = "continuation-analysis--parameter-fredholm"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def title(element):
    return next((c.get("text") for c in element.get("children", [])
                 if c["tag"].split("}")[-1] == "title"), None)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--capsule", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    capsule_raw = args.capsule.read_bytes()
    cap = json.loads(capsule_raw)
    assert cap["format"] == "inactive-single-action-blueprint-delta-v1"
    assert cap["target"] == TARGET and cap["action"]["evidence"].startswith("DRAFT ONLY")
    assert re.fullmatch(r"[0-9a-f]{40}", cap["base_commit"])
    assert set(cap["candidate"]) == FILES
    assert set(cap["baseline"]) == FILES | {"evidence/complete-source-audit.json"}
    assert not args.output.exists(), "Never overwrite an existing directory"
    env = os.environ | {"GIT_NO_LAZY_FETCH": "1", "GIT_OPTIONAL_LOCKS": "0"}

    def git(*commands):
        return subprocess.check_output(["git", *commands], cwd=args.repo, env=env)

    assert git("rev-parse", cap["base_commit"] + "^{tree}").decode().strip() == cap["base_tree"]
    raw = {}
    for name, expected in cap["baseline"].items():
        value = git("show", cap["base_commit"] + ":blueprint/" + name)
        assert len(value) == expected["bytes"] and digest(value) == expected["sha256"]
        blob = hashlib.sha1(b"blob " + str(len(value)).encode() + b"\0" + value).hexdigest()
        assert blob == expected["git_blob"]
        raw[name] = value
    data = {name: json.loads(raw[name]) for name in FILES}
    for name in ["milestones.json", "atomic/catalogue.json"]:
        matching = [n for n in data[name]["nodes"] if n["id"] == TARGET]
        assert len(matching) == 1
        original = matching[0]
        assert all(original[k] == cap["action"][k] for k in ["id", "title", "statement", "assumptions"])
        assert cap["action"]["needs"] == original["needs"] + [FREDHOLM]
        data[name]["nodes"] = [copy.deepcopy(cap["action"]) if n["id"] == TARGET else n
                                for n in data[name]["nodes"]]
    assert sum(n["id"] == TARGET for n in data["frozen.json"]["nodes"]) == 1
    data["frozen.json"]["nodes"] = [copy.deepcopy(cap["frozen_record"]) if n["id"] == TARGET else n
                                    for n in data["frozen.json"]["nodes"]]
    assert list(cap["node_replacements"]) == [TARGET]
    assert len(cap["edge_replacements"]) == 4
    assert all(TARGET in key.split("->") for key in cap["edge_replacements"])
    assert list(cap["new_edges"]) == [FREDHOLM + "->" + TARGET]
    replaced = {"node": 0, "edge": 0}
    inserted = 0

    def replace(element):
        for i, child in enumerate(element.get("children", [])):
            kind = child.get("attributes", {}).get("class")
            key = title(child)
            source = cap["node_replacements"] if kind == "node" else cap["edge_replacements"] if kind == "edge" else {}
            if key in source:
                element["children"][i] = copy.deepcopy(source[key])
                replaced[kind] += 1
            else:
                replace(child)

    def insert(element):
        nonlocal inserted
        if inserted:
            return
        for i, child in enumerate(element.get("children", [])):
            if child.get("attributes", {}).get("class") == "node":
                element["children"].insert(i, copy.deepcopy(next(iter(cap["new_edges"].values()))))
                inserted += 1
                return
        for child in element.get("children", []):
            insert(child)

    replace(data["frozen_layout.json"])
    insert(data["frozen_layout.json"])
    assert replaced == {"node": 1, "edge": 4} and inserted == 1
    data["frozen.lock.json"] = cap["lock"]
    result = {name: raw[name] if name == "layout_areas.json" else encode(data[name]) for name in FILES}
    for name, value in result.items():
        expected = cap["candidate"][name]
        assert len(value) == expected["bytes"] and digest(value) == expected["sha256"], name
    for name, value in result.items():
        path = args.output / "blueprint" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(value)
    print(json.dumps({"status": "exact inactive proposal reconstructed; no proof or live build acceptance",
                      "base": cap["base_commit"], "files": len(result),
                      "capsule_sha256": digest(capsule_raw),
                      "output_sha256": {name: digest(value) for name, value in sorted(result.items())}}, indent=2))


if __name__ == "__main__":
    main()
