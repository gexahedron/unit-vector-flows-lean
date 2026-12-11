#!/usr/bin/env python3
"""Compare cylindrical3 actual project imports with pinned main."""
import hashlib
import json
import re
import subprocess

PROOF = "6540fc04d579afebb498ac37bb09cf26bb2c489b"
MAIN = "b5cb59147d861ab9f8d6bf99dbfcee63080e464b"
ROOTS = [
    "JainFirst.Pairwise.NativeCylindricalOriginalDirectionalAudit",
    "JainFirst.Pairwise.NativeCylindricalOriginalDirectionalFredholm",
    "JainFirst.Pairwise.NativeCylindricalOriginalSpectralEnds",
    "JainFirst.Pairwise.NativeSelectedCylindricalDirectionalWitness",
    "JainFirst.Pairwise.NativeSelectedCylindricalOriginalDirectional"
]
SOURCE_SHA256 = {
    "JainFirst.Pairwise.NativeCylindricalOriginalDirectionalAudit": "29f9b720433b445488e76c242f1cd8c33c156d35c57debe3e48140c6e2e497b6",
    "JainFirst.Pairwise.NativeCylindricalOriginalDirectionalFredholm": "628e94044217d4937f8d9a9071b1ea03145f74ae8d42a3a0f369251e0a98f9a7",
    "JainFirst.Pairwise.NativeCylindricalOriginalSpectralEnds": "d64f227a71d4214165ad95f7847dd16ca9bc21cae5415c1d924e598100eba730",
    "JainFirst.Pairwise.NativeSelectedCylindricalDirectionalWitness": "07f1c7623df775555a8f6ef80a4910efa43e51bf04a58f2d9fc858501064c25d",
    "JainFirst.Pairwise.NativeSelectedCylindricalOriginalDirectional": "e8a90273ccfbdbd5dd3388c2bbc8b0ded4461d7d9b0cde71e72fa20a44fe0cf6"
}
EXISTING_OWNED = set()
PROOF_TREE = "b99b23a8867c8ac981ef5f427ca42bbee8b13e5a"
MAIN_TREE = "85d7f0827ea1e9b4db1b8822cca007f2d764cbf8"
CONTROLS = [
    "tools/lean/ci.py", "tools/lean/local_ci.py", "tools/lean/lean_gate.py",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
]
CONTROL_PINS = {
    "tools/lean/ci.py": {
        "proof": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
        "main": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
    },
    "tools/lean/local_ci.py": {
        "proof": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
        "main": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28"
    },
    "tools/lean/lean_gate.py": {
        "proof": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
        "main": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e"
    },
    "lake-manifest.json": {
        "proof": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
        "main": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10"
    },
    "lean-toolchain": {
        "proof": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
        "main": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"
    },
    "lakefile.toml": {
        "proof": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
        "main": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d"
    },
    ".github/workflows/lean-ci.yml": {
        "proof": "e192af5936d91b85dcf5ac3ff03b3aa3d5a708ebc39da7f63db4900d5a357599",
        "main": "e192af5936d91b85dcf5ac3ff03b3aa3d5a708ebc39da7f63db4900d5a357599"
    }
}
KNOWN_CHANGED_INHERITED = {
    "JainFirst/Unconditional/ContinuationIdentityFace/Selected.lean": {
        "proof": "54e2109ce9aceb7494219047463b81a0c3f0c6c0",
        "main": "5e260612522b652c2383ad5a0e034b57f4d3771d"
    },
    "JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean": {
        "proof": "e38317e53f797d12a52703c36b9f9da8dd2e1af3",
        "main": "6277c8c484c2daef37df704d92ce4118f86fb28a"
    }
}
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_.]*")

def git(*args):
    return subprocess.check_output(["git", *args])

def require(test, message):
    if not test:
        raise ValueError(message)

def inventory(ref):
    rows = git("ls-tree", "-r", "-z", ref, "--", "JainFirst", "JainFirst.lean").split(b"\0")
    result = {}
    for row in rows:
        if not row:
            continue
        left, raw_path = row.split(b"\t", 1)
        mode, kind, oid = left.decode("ascii").split()
        path = raw_path.decode("utf-8")
        require(kind == "blob" and mode == "100644", "Nonregular project entry: " + path)
        require(path not in result, "Duplicate project path")
        result[path] = oid
    return result

def imports(source):
    # Read only Lean's initial module/import header. Nested block and line
    # comments are skipped structurally, so documentation cannot add imports.
    pos, size, words = 0, len(source), []
    while pos < size:
        if source[pos].isspace():
            pos += 1
        elif source.startswith("--", pos):
            end = source.find("\n", pos)
            pos = size if end < 0 else end + 1
        elif source.startswith("/-", pos):
            depth, pos = 1, pos + 2
            while depth:
                require(pos < size, "Unclosed header comment")
                if source.startswith("/-", pos):
                    depth, pos = depth + 1, pos + 2
                elif source.startswith("-/", pos):
                    depth, pos = depth - 1, pos + 2
                else:
                    pos += 1
        else:
            match = re.match(r"[A-Za-z_][A-Za-z0-9_.]*", source[pos:])
            if match is None:
                break
            word = match.group()
            if word in ("module", "prelude"):
                pos += len(word)
                continue
            start = pos
            prefix = re.match(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?", source[pos:])
            if prefix is None:
                break
            pos += len(prefix.group())
            match = MODULE.match(source, pos)
            require(match is not None, "Unsupported import syntax at " + str(start))
            words.append(match.group())
            pos = match.end()
            # The repository uses one imported module per declaration. Reject
            # extra tokens on the same line instead of silently losing them.
            tail = source[pos:source.find("\n", pos) if "\n" in source[pos:] else size].strip()
            require(not tail or tail.startswith("--") or tail.startswith("/-"),
                    "Unsupported multi-module import")
    return words

require(git("rev-parse", "HEAD").decode().strip() == MAIN, "Wrong pinned main checkout")
require(git("status", "--porcelain") == b"", "Dirty checkout")
require(git("rev-parse", PROOF + "^{tree}").decode().strip() == PROOF_TREE, "Wrong accepted proof tree")
require(git("rev-parse", MAIN + "^{tree}").decode().strip() == MAIN_TREE, "Wrong pinned main tree")
require(len(ROOTS) == 5 and set(ROOTS) == set(SOURCE_SHA256), "Wrong accepted root inventory")
require(EXISTING_OWNED <= set(ROOTS) and len(EXISTING_OWNED) == 0, "Wrong existing-owned inventory")
old, current = inventory(PROOF), inventory(MAIN)
owned = {m.replace(".", "/") + ".lean" for m in ROOTS}
existing_owned_paths = {m.replace(".", "/") + ".lean" for m in EXISTING_OWNED}
for path in owned:
    require(path in old, "Owned source is missing: " + path)
    if path in existing_owned_paths:
        require(current.get(path) == old[path], "Existing owned source differs: " + path)
    else:
        require(path not in current, "New owned source collides with pinned main: " + path)
for path, pins in KNOWN_CHANGED_INHERITED.items():
    require(path not in owned, "Changed inherited path was reclassified as owned")
    require(old.get(path) == pins["proof"] and current.get(path) == pins["main"],
            "Changed inherited source identity mismatch: " + path)
control_records = []
require(set(CONTROL_PINS) == set(CONTROLS) | {".github/workflows/lean-ci.yml"}, "Wrong seven-control inventory")
for path, pins in CONTROL_PINS.items():
    before = git("show", PROOF + ":" + path)
    after = git("show", MAIN + ":" + path)
    require(hashlib.sha256(before).hexdigest() == pins["proof"], "Original control pin mismatch: " + path)
    require(hashlib.sha256(after).hexdigest() == pins["main"], "Current control pin mismatch: " + path)
    for ref, raw in [(PROOF, before), (MAIN, after)]:
        oid = git("rev-parse", ref + ":" + path).decode().strip()
        require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == oid,
                "Control Git object mismatch: " + path)
    if path in CONTROLS:
        require(before == after, "Compiler configuration or shared driver changed: " + path)
    else:
        require(before == after, "Shared default workflow differs from the reviewed common pin")
    control_records.append({"path": path, "proof_sha256": pins["proof"], "main_sha256": pins["main"],
                            "identical": before == after})
seen, external, records, pending = set(), set(), [], list(ROOTS)
while pending:
    module = pending.pop()
    if module in seen:
        continue
    seen.add(module)
    require(MODULE.fullmatch(module) is not None, "Noncanonical module")
    path = module.replace(".", "/") + ".lean"
    require(path in old, "Missing original project import: " + path)
    if path not in owned:
        require(current.get(path) == old[path], "Changed or missing reachable import: " + path)
    raw = git("show", PROOF + ":" + path)
    require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == old[path],
            "Original project Git object mismatch: " + path)
    if path in owned:
        require(hashlib.sha256(raw).hexdigest() == SOURCE_SHA256[module], "Accepted owned source pin mismatch: " + path)
    source = raw.decode("utf-8")
    children = imports(source)
    records.append({"module": module, "blob": old[path],
                    "source_sha256": hashlib.sha256(raw).hexdigest(),
                    "imports": children})
    for child in children:
        if child == "JainFirst" or child.startswith("JainFirst."):
            pending.append(child)
        else:
            external.add(child)
reachable_paths = {module.replace(".", "/") + ".lean" for module in seen}
require(not (set(KNOWN_CHANGED_INHERITED) & reachable_paths),
        "A changed inherited source is reachable from the accepted roots")
require(owned <= reachable_paths, "An accepted root was omitted from traversal")
records.sort(key=lambda row: row["module"])
closure_bytes = (json.dumps(records, sort_keys=True, separators=(",", ":")) + "\n").encode()
require(git("status", "--porcelain") == b"", "Checkout changed")
print(json.dumps({
    "status": "PASS-exact-project-import-closure",
    "proof": PROOF, "main": MAIN, "owned_roots": ROOTS,
    "project_module_count": len(records), "unchanged_dependency_count": len(records) - len(ROOTS),
    "closure_record_bytes": len(closure_bytes),
    "closure_record_sha256": hashlib.sha256(closure_bytes).hexdigest(),
    "external_import_count": len(external),
    "controls_equal": sorted(CONTROL_PINS),
    "controls": control_records,
    "existing_owned_identical": sorted(EXISTING_OWNED),
    "new_owned_roots": sorted(set(ROOTS) - EXISTING_OWNED),
    "changed_inherited_paths_outside_closure": sorted(KNOWN_CHANGED_INHERITED),
    "proof_tree": PROOF_TREE, "main_tree": MAIN_TREE,
    "shared_workflow_qualification": "All seven explicitly pinned compiler/package/driver/default-workflow controls are byte-identical. The shared lean-ci.yml is not executed by this source-only job; its common original/current SHA256 is explicitly recorded.",
    "qualification": "Source closure comparison only against the exact pinned main tree. Acceptance on a later main requires independent successor compatibility. Original receipt and mathematical acceptance remain separate. External packages are pinned by identical lake-manifest, toolchain and lakefile. This is not a new Lean compiler execution."
}, indent=2, sort_keys=True))
