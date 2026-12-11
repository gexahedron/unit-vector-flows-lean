#!/usr/bin/env python3
"""Compare the actual project import closure of an accepted source with pinned main."""
import hashlib
import json
import re
import subprocess

PROOF = "7d05e3a259c1c6c90c2f848733f22c1ad2f72386"
MAIN = "95449711ad52a8c5c64f0ab22c7f789d4c35f41e"
ROOTS = [
    "JainFirst.Analysis.SpatialCoefficientFirstJetLp",
    "JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining",
    "JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientOperators",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutatorsAudit",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets",
    "JainFirst.Pairwise.NativeFramedSectionCentreCoefficient",
    "JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight"
]
SOURCE_SHA256 = {
    "JainFirst.Analysis.SpatialCoefficientFirstJetLp": "9a8f3532237e384992e33251650b3a9aebe173dbc4516cdb332c890f78044191",
    "JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining": "4a4256f45ed6379728817ef1b1053a95d79222a42cabd21eda3eb4ffc9b64fea",
    "JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect": "c2c9e8d5dbdd341fe7eb22e7aced584057e94b0db80eb6185ad85b7bca147fb2",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance": "a09875112141f46f02919bef848d26de19ff0a4801459a2ba70ea7a91e5d4606",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientOperators": "0acea732f810d5d1fe68b8955572892dfebcddaa48d2c928070e0f130e0b5278",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutators": "199295558e9873d921c219f00032f209d834595259aa51b368347937d7527805",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffCommutatorsAudit": "fd8b5fe7aa738dea83f186b2780547daea3550f1792f23c32853bd5146f8b7c7",
    "JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps": "daf45f982dbccb24fb0bab79e09c2855c5e7b30c5354721d71f8379d74e97c0d",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars": "bba708fce19f8ffdc2c778ac0b47daac249d49f541bce800179f7497a78327ec",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame": "ecf053ede9ce08fb64d3e85c7fb267b1543a6e5b40f7f2fed5351a05e7a5b848",
    "JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets": "3eefb1120061f1a60ddd15544ea3a0161dd2ae5e3a303d15f474bd39369082c7",
    "JainFirst.Pairwise.NativeFramedSectionCentreCoefficient": "1d016ea0cfa1918ccfc1963231cdc807eaad0ed5fa5936f0c7a7c4bcc3fe4066",
    "JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient": "9bac3ef3f4cee6ff09f5bfb893503eefbdb9cd8aabf5223cddeaa9bd83998dde",
    "JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight": "d1bf0ef2f5b804f86a3e47fbeb85e6038ecb0f70dec8316fed366895dd5bbce8"
}
EXISTING_OWNED = set([
    "JainFirst.Analysis.SpatialCoefficientFirstJetLp",
    "JainFirst.Pairwise.NativeFramedSectionCentreCoefficient",
    "JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient"
])
PROOF_TREE = "81e0e25b2d0675b3ca69d2be27addec2664c08fc"
MAIN_TREE = "6e217a425aed01b7deb1b791ca3e2ab06fa6b4d4"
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
        "proof": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45",
        "main": "e192af5936d91b85dcf5ac3ff03b3aa3d5a708ebc39da7f63db4900d5a357599"
    }
}
KNOWN_CHANGED_INHERITED = {
    "JainFirst/Unconditional/ContinuationLevelClass/InteriorActualForestSphericalLeaf.lean": {
        "proof": "dcb945708b4bccb533ad850d24b2d95729737c94",
        "main": "cb7b4afbce378e61cb14a1db5972c1a231b830c3"
    },
    "JainFirst/Unconditional/ContinuationLevelClass/InteriorFixedSphericalLeaf.lean": {
        "proof": "d908176aa4563f31c4f55d866ed22e2672c0b113",
        "main": "4828c0682e741dd59a223a185197656f4e285439"
    },
    "JainFirst/Unconditional/ContinuationLevelClass/InteriorLeafActualSurgery.lean": {
        "proof": "7e35a4b0da2c237705e54cd54ecc3deff57d5ab7",
        "main": "b50138467234c73af91b59a3e180e3a50f2a53a9"
    },
    "JainFirst/Unconditional/ContinuationLevelClass/InteriorLeafHomotopy.lean": {
        "proof": "ee794dbe6fa2101a00a9113f06c8e406c4e35311",
        "main": "11de49c1d4047469a1731484024d384ed7fda7e5"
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
require(len(ROOTS) == 14 and set(ROOTS) == set(SOURCE_SHA256), "Wrong accepted root inventory")
require(EXISTING_OWNED <= set(ROOTS) and len(EXISTING_OWNED) == 3, "Wrong existing-owned inventory")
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
        require(before != after, "Expected separately reviewed workflow difference is absent")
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
        "A changed LevelClass source is reachable from the accepted roots")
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
    "controls_equal": CONTROLS,
    "controls": control_records,
    "existing_owned_identical": sorted(EXISTING_OWNED),
    "new_owned_roots": sorted(set(ROOTS) - EXISTING_OWNED),
    "changed_inherited_paths_outside_closure": sorted(KNOWN_CHANGED_INHERITED),
    "proof_tree": PROOF_TREE, "main_tree": MAIN_TREE,
    "shared_workflow_qualification": "The separately pinned lean-ci.yml differs; it is not executed by this source-only job. Its original/current SHA256 values are explicitly recorded. The other six compiler/package/driver controls are byte-identical.",
    "qualification": "Source closure comparison only. External packages are pinned by identical lake-manifest, toolchain and lakefile. This is not a new Lean compiler execution."
}, indent=2, sort_keys=True))
