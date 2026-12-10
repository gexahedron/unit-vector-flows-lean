#!/usr/bin/env python3
"""Hydrate authenticated current normal-builder inputs into private storage only."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

BASE = Path("/tmp/paper-audit-9bf8-blueprint")
SNAPSHOT = BASE / "snapshot"
STATE = BASE / "state"
SEEDS = BASE / "seeds"
MAIN = "69d9305aca0788b8f61db395d952da19be64a2b2"
ROOT_TREE = "f4d388faf1fa249edfdb5694b27a74b802464fac"
MAX_BYTES = 192 * 1024 * 1024
REPOSITORIES = [Path("/tmp/jain-simplify-7257/repo"),
                Path("/tmp/jain-f15f-closure-repo")]
ROOTS = [SEEDS, SNAPSHOT, *REPOSITORIES,
         Path("/workspace/scratch/9bf865d280bd/source"),
         Path("/workspace/scratch/9bf865d280bd/candidate")]
ENV = dict(os.environ, GIT_NO_LAZY_FETCH="1")
tree = json.loads((BASE / "expected-main-tree.json").read_text())

def object_hash(kind, raw):
    return hashlib.sha1(kind.encode() + b" " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def blob(raw):
    return object_hash("blob", raw)

def tree_hash():
    nested = {}
    for path, entry in tree.items():
        current = nested
        for part in path.split("/")[:-1]:
            current = current.setdefault(part, {})
        current[path.split("/")[-1]] = entry
    def digest(node):
        rows = []
        for name, value in node.items():
            leaf = "sha" in value and "mode" in value
            mode, sha = (value["mode"], value["sha"]) if leaf else ("40000", digest(value))
            rows.append((name.encode() + (b"" if leaf else b"/"),
                         mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(sha)))
        return object_hash("tree", b"".join(row for _, row in sorted(rows)))
    return digest(nested)

assert tree_hash() == ROOT_TREE, "Complete current input tree authentication failed"
for path in (SNAPSHOT, STATE, SEEDS):
    path.mkdir(parents=True, exist_ok=True)
batches = []
for repo in REPOSITORIES:
    if (repo / ".git").exists():
        process = subprocess.Popen(["git", "cat-file", "--batch"], cwd=repo, env=ENV,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        batches.append((repo, process))
inventory, missing, required = {}, {}, set()
total_bytes = 0

def exact_read(stream, size):
    parts = []
    while size:
        part = stream.read(size)
        if not part:
            raise RuntimeError("Unexpected EOF")
        parts.append(part)
        size -= len(part)
    return b"".join(parts)

def get(path):
    global total_bytes
    assert path and not Path(path).is_absolute() and ".." not in Path(path).parts
    required.add(path)
    entry = tree.get(path)
    if entry is None:
        missing[path] = {"reason": "Not in the complete authenticated current main tree"}
        return None
    assert entry["type"] == "blob" and entry["mode"] in ("100644", "100755")
    data = origin = None
    for root in ROOTS:
        file = root / path
        if file.is_file() and not file.is_symlink():
            candidate = file.read_bytes()
            if blob(candidate) == entry["sha"]:
                data, origin = candidate, str(root)
                break
    if data is None:
        for repo, process in batches:
            process.stdin.write((entry["sha"] + "\n").encode())
            process.stdin.flush()
            header = process.stdout.readline().decode().strip().split()
            if len(header) == 2 and header[1] == "missing":
                continue
            assert len(header) == 3 and header[:2] == [entry["sha"], "blob"], (path, header)
            candidate = exact_read(process.stdout, int(header[2]))
            assert process.stdout.read(1) == b"\n"
            assert blob(candidate) == entry["sha"]
            data, origin = candidate, str(repo) + " existing Git blob"
            break
    if data is None:
        missing[path] = entry
        return None
    if path not in inventory:
        total_bytes += len(data)
        assert total_bytes <= MAX_BYTES
        inventory[path] = dict(entry, bytes=len(data),
            sha256=hashlib.sha256(data).hexdigest(), origin=origin)
    destination = SNAPSHOT / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    if not destination.is_file() or destination.read_bytes() != data:
        destination.write_bytes(data)
    destination.chmod(0o755 if entry["mode"] == "100755" else 0o644)
    missing.pop(path, None)
    return data

def obj(path):
    raw = get(path)
    if raw is None:
        raise RuntimeError("Missing prerequisite metadata: " + path)
    return json.loads(raw)

metadata = [
    "AGENTS.md", "blueprint/build.py", "blueprint/organized_layout.py",
    "blueprint/template.html", "blueprint/archive_template.html",
    "blueprint/milestones.json", "blueprint/math-references.json",
    "blueprint/archived.json", "blueprint/layout_areas.json", "blueprint/frozen.json",
    "blueprint/frozen_layout.json", "blueprint/frozen.lock.json", "blueprint/README.md",
    "blueprint/index.html", "blueprint/archived.html", "blueprint/bundled.html",
    "blueprint/dependency_graph.svg", "blueprint/atomic/manifest.json",
    "blueprint/atomic/before-milestones.json", "blueprint/atomic/before-math-references.json",
    "blueprint/atomic/coverage.json", "blueprint/atomic/decisions.json",
    "blueprint/atomic/catalogue.json", "blueprint/pruning/manifest.json",
    "blueprint/pruning/catalogue.json", "blueprint/pruning/catalogue-math-references.json",
    "blueprint/pruning/decisions.json", "blueprint/pruning/before-milestones.json"]
paths = set(metadata)
failure = None
try:
    milestones = obj("blueprint/milestones.json")
    catalogue = obj("blueprint/atomic/catalogue.json")
    audit_path = "blueprint/" + milestones["meta"]["sourceAudit"]
    audit = obj(audit_path)
    paths.add(audit_path)
    paths.update(audit["sourceSha256"])
    for path in ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                 "blueprint/atomic/before-milestones.json", "blueprint/archived.json",
                 "blueprint/pruning/catalogue.json", "blueprint/pruning/before-milestones.json"]:
        for node in obj(path)["nodes"]:
            paths.update(node["files"])
    for packet in catalogue.get("sourceEvidence", {}).values():
        paths.update(record["path"] for record in packet.get("records", []))
    paths.update("blueprint/" + path for path in obj("blueprint/atomic/manifest.json")["preserved"])
    paths.update("blueprint/pruning/" + path for path in obj("blueprint/pruning/manifest.json")["before"])
    for path in ["blueprint/math-references.json", "blueprint/atomic/before-math-references.json",
                 "blueprint/pruning/catalogue-math-references.json"]:
        for source in obj(path)["sources"].values():
            paths.update(source[field] for field in ("path", "tex") if source.get(field))
    for path in sorted(paths):
        get(path)
    if not missing:
        for path, expected in audit["sourceSha256"].items():
            assert inventory[path]["sha256"] == expected, path
except Exception as error:
    failure = repr(error)
finally:
    for _, process in batches:
        process.stdin.close()
        process.wait(timeout=30)
    for name, value in [("missing.json", missing), ("inventory.json", inventory),
                        ("required-paths.json", sorted(paths))]:
        (STATE / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    receipt = {"schema": "composition-current-normal-render-hydration-v1",
        "main": MAIN, "root_tree": ROOT_TREE,
        "authenticated_current_repository_blob_count": len(tree),
        "snapshot": str(SNAPSHOT), "hydrated_files": len(inventory),
        "bytes": total_bytes, "missing_files": len(missing), "failure": failure,
        "builder_run": False, "metadata_status_changed": False,
        "git_network_fetch": False, "peer_writes": False, "acceptance_claimed": False,
        "inventory_sha256": hashlib.sha256((STATE / "inventory.json").read_bytes()).hexdigest(),
        "helper_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (STATE / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))
assert failure is None, failure
assert not missing, "Only exact missing immutable inputs remain"
