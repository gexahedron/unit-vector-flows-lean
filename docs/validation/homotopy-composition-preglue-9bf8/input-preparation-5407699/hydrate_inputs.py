#!/usr/bin/env python3
"""Restore pinned render inputs only. No builder, compiler, fetch, or Git mutation."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

BASE = Path("/tmp/jain-9bf8-final-render-5407699")
REPOSITORY = Path("/workspace/scratch/f3f967baf236/repo")
SNAPSHOT = BASE / "snapshot"
SEEDS = BASE / "seeds"
STATE = BASE / "state"
SOURCE = "63059797f4d0c3bce619ba41c3ae927948f96889"
MAIN = "5407699b889da9a8896fc87f6ba8559024d188ba"
BLUEPRINT_TREE = "3f327baa8c700ab6c688647a50408b7545865a43"
DELTA_SHA256 = "8393b15fb6fdb1e33a2e0a80c9fda9e2a70d32126e11340207039b789b3b798a"
MAX_BYTES = 192 * 1024 * 1024
ENV = dict(os.environ, GIT_NO_LAZY_FETCH="1")
OWNED = {
    "Generic": "0f39ec88113450d4bb8c850d68e0d62434c2cf8d",
    "Tracks": "e458459303718dd7d1df54b309fe720cdb4c3e75",
    "Selected": "8b18948e08a3173d43994f243bafca73e9c96500",
    "Main": "3d65019b2f7aced3c7d1bbf2e0f983d4b86bd1e1",
    "Audit": "76c49c2d79b84642b062d91344f6bba11ace2f81",
}

def git_object(kind, data):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()

def git_blob(data):
    return git_object("blob", data)

def path_guard(name):
    p = Path(name)
    assert not p.is_absolute() and ".." not in p.parts and name, name

for directory in (SNAPSHOT, SEEDS, STATE):
    directory.mkdir(parents=True, exist_ok=True)
raw_delta = (BASE / "main540-compatibility.json").read_bytes()
assert hashlib.sha256(raw_delta).hexdigest() == DELTA_SHA256
review = json.loads(raw_delta)
delta = review["complete_repository_path_inventory"]
assert delta["source_new"] == MAIN
raw_tree = subprocess.check_output(
    ["git", "ls-tree", "-r", "-z", SOURCE], cwd=REPOSITORY, env=ENV)
tree = {}
for item in raw_tree.split(b"\0"):
    if item:
        info, path = item.split(b"\t", 1)
        mode, kind, sha = info.decode().split()
        tree[path.decode()] = {"mode": mode, "type": kind, "sha": sha}
assert len(tree) == 22572
for item in delta["changed_existing"]:
    name = item["path"]
    path_guard(name)
    if name.startswith("blueprint/"):
        assert tree[name]["sha"] == item["old"], name
    tree[name] = {"mode": tree.get(name, {}).get("mode", "100644"),
                  "type": "blob", "sha": item["new"]}
for item in delta["added_files"]:
    name = item["path"]
    path_guard(name)
    assert item["type"] == "blob"
    assert name not in tree or tree[name]["sha"] == item["sha"], name
    tree[name] = {"mode": "100644", "type": "blob", "sha": item["sha"]}

# Independently reconstruct the complete current blueprint Git tree by leaf IDs.
def subtree_identity(prefix):
    nested = {}
    for name, entry in tree.items():
        if name.startswith(prefix + "/"):
            parts = name[len(prefix) + 1:].split("/")
            node = nested
            for part in parts[:-1]:
                node = node.setdefault(part, {})
            node[parts[-1]] = entry
    def digest(node):
        encoded = []
        for name, entry in node.items():
            is_blob = isinstance(entry, dict) and "sha" in entry and "mode" in entry
            mode, sha = (entry["mode"], entry["sha"]) if is_blob else ("40000", digest(entry))
            key = name.encode() + (b"" if is_blob else b"/")
            encoded.append((key, mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(sha)))
        return git_object("tree", b"".join(row for _, row in sorted(encoded)))
    return digest(nested)
assert subtree_identity("blueprint") == BLUEPRINT_TREE

supplemental = json.loads((BASE / "supplemental-inputs.json").read_text())
assert supplemental["source"] == MAIN
assert {row["path"] for row in supplemental["files"]} == {
    "JainFirst/Analysis/CompactEscape.lean",
    "JainFirst/Analysis/CompactEscapeAudit.lean"}
for row in supplemental["files"]:
    assert row["source_url"].endswith("?ref=" + MAIN)
    assert row["path"] not in tree
    tree[row["path"]] = {key: row[key] for key in ("mode", "type", "sha")}

for name, sha in OWNED.items():
    path = "JainFirst/Unconditional/HomotopyCompositionPreglue/" + name + ".lean"
    assert tree[path]["sha"] == sha
(STATE / "expected-input-tree.json").write_text(json.dumps(tree, sort_keys=True) + "\n")

paper_suffix = "/paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf"
found = subprocess.run(["rg", "--files", "/workspace/scratch", "/workspace/library-files",
                        "-g", "s2_flows_bridgeless_graphs.pdf"],
                       capture_output=True, text=True, check=False)
roots = [SEEDS, SNAPSHOT, REPOSITORY,
         Path("/workspace/scratch/9bf865d280bd/source"),
         Path("/workspace/scratch/9bf865d280bd/validation/source")]
roots.extend(Path(p[:-len(paper_suffix)]) for p in found.stdout.splitlines()
             if p.endswith(paper_suffix))
roots = list(dict.fromkeys(roots))
missing = {}
inventory = {}
required = set()
total_bytes = 0
batch = subprocess.Popen(["git", "cat-file", "--batch"], cwd=REPOSITORY, env=ENV,
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE)

def exact_read(stream, size):
    parts = []
    remaining = size
    while remaining:
        part = stream.read(remaining)
        if not part:
            raise RuntimeError("Unexpected end of cat-file output")
        parts.append(part)
        remaining -= len(part)
    return b"".join(parts)

def get(name):
    global total_bytes
    path_guard(name)
    required.add(name)
    if name not in tree:
        missing[name] = {"reason": "path not covered by authenticated source/delta inventory"}
        return None
    entry = tree[name]
    assert entry["type"] == "blob" and entry["mode"] in ("100644", "100755"), name
    data = None
    origin = None
    for root in roots:
        path = root / name
        if path.is_file() and not path.is_symlink():
            candidate = path.read_bytes()
            if git_blob(candidate) == entry["sha"]:
                data, origin = candidate, str(root)
                break
    if data is None:
        batch.stdin.write((entry["sha"] + "\n").encode())
        batch.stdin.flush()
        head = batch.stdout.readline().decode().strip().split()
        if len(head) == 2 and head[1] == "missing":
            missing[name] = entry
            return None
        assert head[0] == entry["sha"] and head[1] == "blob", (name, head)
        data = exact_read(batch.stdout, int(head[2]))
        assert batch.stdout.read(1) == b"\n"
        assert git_blob(data) == entry["sha"], name
        origin = "already-present Git object; GIT_NO_LAZY_FETCH=1"
    if name not in inventory:
        total_bytes += len(data)
        assert total_bytes <= MAX_BYTES
        inventory[name] = dict(entry, bytes=len(data),
            sha256=hashlib.sha256(data).hexdigest(), origin=origin)
    destination = SNAPSHOT / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    if not destination.is_file() or destination.read_bytes() != data:
        destination.write_bytes(data)
    destination.chmod(0o755 if entry["mode"] == "100755" else 0o644)
    missing.pop(name, None)
    return data

def obj(name):
    data = get(name)
    if data is None:
        raise RuntimeError("Missing prerequisite metadata: " + name)
    return json.loads(data)

metadata = [
    "blueprint/build.py", "blueprint/organized_layout.py",
    "blueprint/template.html", "blueprint/archive_template.html",
    "blueprint/milestones.json", "blueprint/math-references.json",
    "blueprint/archived.json", "blueprint/layout_areas.json",
    "blueprint/frozen.json", "blueprint/frozen_layout.json",
    "blueprint/frozen.lock.json", "blueprint/README.md",
    "blueprint/index.html", "blueprint/archived.html", "blueprint/bundled.html",
    "blueprint/dependency_graph.svg", "blueprint/atomic/manifest.json",
    "blueprint/atomic/before-milestones.json", "blueprint/atomic/before-math-references.json",
    "blueprint/atomic/coverage.json", "blueprint/atomic/decisions.json",
    "blueprint/atomic/catalogue.json", "blueprint/pruning/manifest.json",
    "blueprint/pruning/catalogue.json", "blueprint/pruning/catalogue-math-references.json",
    "blueprint/pruning/decisions.json", "blueprint/pruning/before-milestones.json", "AGENTS.md"]
paths = set(metadata)
audit = None
try:
    milestones = obj("blueprint/milestones.json")
    catalogue = obj("blueprint/atomic/catalogue.json")
    audit_path = "blueprint/" + milestones["meta"]["sourceAudit"]
    audit = obj(audit_path)
    paths.add(audit_path)
    paths.update(audit["sourceSha256"])
    for name in [
        "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/atomic/before-milestones.json", "blueprint/archived.json",
        "blueprint/pruning/catalogue.json", "blueprint/pruning/before-milestones.json"]:
        for node in obj(name)["nodes"]:
            paths.update(node["files"])
    for packet in catalogue.get("sourceEvidence", {}).values():
        paths.update(record["path"] for record in packet.get("records", []))
    paths.update("blueprint/" + name
        for name in obj("blueprint/atomic/manifest.json")["preserved"])
    paths.update("blueprint/pruning/" + name
        for name in obj("blueprint/pruning/manifest.json")["before"])
    for name in [
        "blueprint/math-references.json", "blueprint/atomic/before-math-references.json",
        "blueprint/pruning/catalogue-math-references.json"]:
        for source in obj(name)["sources"].values():
            paths.update(source[field] for field in ("path", "tex") if source.get(field))
    paths.update("JainFirst/Unconditional/HomotopyCompositionPreglue/" + name + ".lean"
                 for name in OWNED)
    paths.add("docs/validation/homotopy-composition-preglue-9bf8/original-contract-review.md")
    for name in sorted(paths):
        get(name)
    if not missing:
        for name, expected in audit["sourceSha256"].items():
            assert inventory[name]["sha256"] == expected, name
        active = {n["id"]: n for n in milestones["nodes"]}
        assert active["generic-topology--escape-from-unique-limits"]["status"] == "proved"
        assert active["continuation-homotopies--composition-preglue"]["status"] == "open"
        counts = {status: sum(n["status"] == status for n in active.values())
                  for status in ("proved", "open", "conditional")}
        assert counts == {"proved": 611, "open": 127, "conditional": 10}, counts
finally:
    batch.stdin.close()
    batch.wait(timeout=30)
    for name, value in [
        ("missing.json", missing), ("inventory.json", inventory),
        ("required-paths.json", sorted(paths))]:
        (STATE / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    receipt = {
        "schema": "composition-final-render-input-hydration-v1",
        "baseMain": MAIN, "sourceOverlay": SOURCE,
        "blueprintTree": BLUEPRINT_TREE,
        "compatibilityReviewBlob": "0f11098490cc827947bb0a9bbe410487f66ce273",
        "compatibilityReviewSha256": DELTA_SHA256,
        "snapshot": str(SNAPSHOT), "hydratedFiles": len(inventory),
        "bytes": total_bytes, "missingFiles": len(missing),
        "missing": list(missing), "builderRun": False,
        "metadataStatusChanged": False, "acceptanceClaimed": False,
        "gitNetworkFetch": False, "peerWrites": False,
        "scope": "Only authenticated normal-render inputs, not a complete checkout",
        "inventorySha256": hashlib.sha256((STATE / "inventory.json").read_bytes()).hexdigest(),
        "helperSha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (STATE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))
assert not missing, "Stop: request only these missing immutable input blobs"
