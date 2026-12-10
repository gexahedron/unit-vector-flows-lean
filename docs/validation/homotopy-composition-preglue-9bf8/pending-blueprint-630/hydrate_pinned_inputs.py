#!/usr/bin/env python3
"""Hydrate only the pinned blueprint builder's inputs; never fetch Git objects."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

REF = "63059797f4d0c3bce619ba41c3ae927948f96889"
REPOSITORY = Path("/workspace/scratch/f3f967baf236/repo")
SNAPSHOT = Path("/tmp/jain-9bf8-blueprint-snapshot")
STATE = Path("/tmp/jain-9bf8-blueprint-state")
MAX_BYTES = 192 * 1024 * 1024
ENV = dict(os.environ, GIT_NO_LAZY_FETCH="1")
STATE.mkdir(exist_ok=True)
SNAPSHOT.mkdir(exist_ok=True)
raw_tree = subprocess.check_output(
    ["git", "ls-tree", "-r", "-z", REF], cwd=REPOSITORY, env=ENV)
tree = {}
for item in raw_tree.split(b"\0"):
    if item:
        info, path = item.split(b"\t", 1)
        mode, kind, sha = info.decode().split()
        tree[path.decode()] = {"mode": mode, "type": kind, "sha": sha}
assert len(tree) == 22572
(STATE / "tree.json").write_text(json.dumps(tree, indent=2) + "\n")
missing = {}
inventory = {}
batch = subprocess.Popen(
    ["git", "cat-file", "--batch"], cwd=REPOSITORY, env=ENV,
    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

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
    entry = tree[name]
    assert entry["type"] == "blob" and entry["mode"] in ("100644", "100755"), name
    data = None
    origin = None
    for root in (SNAPSHOT, REPOSITORY):
        path = root / name
        if path.is_file():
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
        inventory[name] = dict(entry, bytes=len(data),
            sha256=hashlib.sha256(data).hexdigest(), origin=origin)
        assert sum(v["bytes"] for v in inventory.values()) <= MAX_BYTES
    destination = SNAPSHOT / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    if not destination.is_file() or destination.read_bytes() != data:
        destination.write_bytes(data)
    destination.chmod(0o755 if entry["mode"] == "100755" else 0o644)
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
        for name in ("Generic", "Tracks", "Selected", "Main", "Audit"))
    paths.add("docs/validation/homotopy-composition-preglue-9bf8/original-contract-review.md")
    for name in sorted(paths):
        assert not Path(name).is_absolute() and ".." not in Path(name).parts
        get(name)
finally:
    batch.stdin.close()
    batch.wait(timeout=30)
    (STATE / "missing.json").write_text(json.dumps(missing, indent=2) + "\n")
    (STATE / "inventory.json").write_text(json.dumps(inventory, indent=2) + "\n")
    (STATE / "required-paths.json").write_text(json.dumps(sorted(paths), indent=2) + "\n")
    print(json.dumps({"sourceCommit": REF, "hydratedFiles": len(inventory),
        "bytes": sum(v["bytes"] for v in inventory.values()),
        "missingFiles": len(missing), "missing": list(missing)}))
assert not missing, "Pinned missing files must be hydrated from immutable GitHub blobs"
