#!/usr/bin/env python3
"""Prepare exactly one accepted blueprint update in a NEW output directory.

This is a candidate generator, not a proof verifier or a publication command.
It reads a fully materialized prospective-input tree without modifying it.
A complete root acceptance input and its externally supplied digest are mandatory.
The caller applies the three candidate JSON files and runs the unchanged ordinary
blueprint/build.py on the actual staged repository. No Lean, Git, build, network,
commit, ref update, relayout, or acceptance inference is performed here.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
import re
import sys
from collections import Counter
from pathlib import Path, PurePosixPath

ACTION = "continuation-maps--breaking-equation-continuity"
RECORD = "continuationEquationContinuity830f"
PROOF = "ce64be11f681e2d7f4a14d503af8c8fc723df174"
CHECKED = "6f8e253b4d31f85943402b7810f9375e7a2dea9f"
PREFIX = "JainFirst/Unconditional/ContinuationEquationContinuity/"
MANIFEST = "ci/lean/contributions/continuation-equation-continuity-20261209-830f.json"
MILESTONES = "blueprint/milestones.json"
AUDIT = "blueprint/evidence/complete-source-audit.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
OWN_EVIDENCE = "blueprint/evidence/continuation-equation-continuity-830f/"
OLD_ACTION_DIGEST = "2c2e07a111ae10e5e4fd70f30343c7a09a07ea1110b92e4ed7f4fe17996b7d22"
EXPECTED = {
    "AGENTS.md": "e8ee80c9155a866605280483f2180c90a3c6f98a2b5543fe60c90589576c8c62",
    "blueprint/build.py": "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3",
    "blueprint/template.html": "771c80fc5c2443648dd0afc8bea52beb4382fd7053e11da7b3b5df28c1cdfb4e",
    "blueprint/frozen.lock.json": "0bd8bdceb04b6c364035399d40b5f8eb1afa510adbe53563efc57ab8114cc6d3",
    "blueprint/layout_areas.json": "3335c4f8db7bdbb01fd60f3d2630a7a0b3ffa872005ee337baac9c58ca12b43a",
    "blueprint/math-references.json": "3f498265bd3f4be2909d6b196c0492b7eaf57897feda27cc78fe7ca5ce2d8854",
    MANIFEST: "b5598fa1a1fe5d11d4ce566c14136d1430ae215611bcc5a46eb2947ab79634cc",
    PREFIX + "original-action.json": "596ef6ffcc1cc9c77b72c3e91129651fa7dedb81b4dcab45ea4526223d4fc287",
    PREFIX + "CONTRACT.md": "9639972a75c6cb5876d4f45843e513b79a714c28454934faff0a3ef91e5ba021",
}
CHECKS = [
    ("Retained.lean", "continuousRetainedPaperFrames", "The literal original-type projection of one joint stronger selection."),
    ("Retained.lean", "continuousRetainedPaperFrames_continuous", "The same exact chosen family has the joint certificate."),
    ("Retained.lean", "PaperRetainedIsContinuous", "All nine branches; the original weight, traces and joint retained properties."),
    ("Paper.lean", "paperContinuousFrames", "Every original paper constructor and original input; no new analytic premise."),
    ("PaperStatement.lean", "PaperContinuousFrames", "The nine original cases with the stronger predicates."),
    ("EquationNativeContinuity.lean", "HasLocalGaugeNativeC1", "Actual background/offset continuity and one shared positive ball with regional, full state-C1 and native-map conclusions."),
    ("EquationContinuity.lean", "UniformStateC1OnClosedBall", "Uniform continuity of the full state Frechet derivative in operator norm on the same closed ball."),
    ("EquationGaugeContinuity.lean", "gaugeSource_base", "The original-weight source gauge equals identity at its base; the target is fixed."),
    ("FramesNaturality.lean", "FullFibreReadoutNatural", "Full displacement readout naturality for the same retained tube."),
    ("CompactClass.lean", "CompactContinuousFramesOf", "One compact family before every base neck, for both signs and the complete original ends."),
    ("MovingClass.lean", "MovingContinuousFramesOf", "One moving family and its planar data before every base neck, for both signs and directions."),
    ("JainFirst/Pairwise/TrineSpatialGluingGaugeFamilyContinuous.lean", "ContinuousWeightedSourceGaugeFamily", "Original trace-space equivalences with the six norm-continuous forward/inverse derivative fields."),
]

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def safe(root, name):
    require(isinstance(name, str) and name and "\\" not in name, "Invalid path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and str(p) == name, "Unsafe path: " + name)
    out = root.joinpath(*p.parts).resolve()
    require(out.is_relative_to(root), "Path escapes staging root: " + name)
    return out

def checked_bytes(root, name, digest):
    require(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest), "Invalid SHA256: " + name)
    path = safe(root, name)
    require(path.is_file(), "Missing required file: " + name)
    data = path.read_bytes()
    require(sha(data) == digest, "Hash mismatch; do not refresh this binding: " + name)
    return data

def append_hash(mapping, name, digest):
    require(name not in mapping or mapping[name] == digest, "Existing hash conflicts: " + name)
    mapping[name] = digest

def serialized(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", required=True, type=Path)
    parser.add_argument("--acceptance-input", required=True, type=Path)
    parser.add_argument("--acceptance-input-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    require(__debug__, "Do not run with Python assertion checks disabled")
    stage = args.stage.resolve()
    out = args.output.resolve()
    require(stage.is_dir(), "A fully materialized staging tree is required")
    require(not out.exists() and not out.is_relative_to(stage) and not stage.is_relative_to(out),
            "Output must be a NEW directory outside the input staging tree")
    input_bytes = args.acceptance_input.read_bytes()
    require(sha(input_bytes) == args.acceptance_input_sha256, "Acceptance-input digest mismatch")
    decision = json.loads(input_bytes)
    require(set(decision) == {"schema", "decision", "action", "proofHead", "checkedIntegration",
                             "base_snapshot", "finalReport", "ownedSourceSha256", "reviewFiles"},
            "Unknown/incomplete acceptance-input schema")
    require(decision["schema"] == "continuation-equation-continuity.blueprint-acceptance-input.830f/v1",
            "Wrong acceptance-input version")
    require(decision["decision"] == "accept-original-action", "Final root acceptance is not present")
    for key, value in {"action": ACTION, "proofHead": PROOF, "checkedIntegration": CHECKED}.items():
        require(decision[key] == value, "Acceptance input is for a different " + key)
    base = decision["base_snapshot"]
    require(isinstance(base, dict) and set(base) == {"main", "prospectiveInputTree", "metadata"},
            "Missing root-approved base_snapshot")
    for key in ("main", "prospectiveInputTree"):
        require(isinstance(base[key], str) and re.fullmatch(r"[0-9a-f]{40}", base[key]),
                "Invalid base_snapshot Git identity: " + key)
    require(isinstance(base["metadata"], dict) and set(base["metadata"]) == {MILESTONES, AUDIT, CATALOGUE},
            "base_snapshot must bind exactly the three mutable metadata inputs")
    mutable_hashes = {}
    for name, binding in base["metadata"].items():
        require(isinstance(binding, dict) and set(binding) == {"gitBlob", "sha256"},
                "Incomplete metadata blob/hash binding: " + name)
        require(isinstance(binding["gitBlob"], str) and re.fullmatch(r"[0-9a-f]{40}", binding["gitBlob"]),
                "Invalid metadata Git blob: " + name)
        data = checked_bytes(stage, name, binding["sha256"])
        git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        require(git_blob == binding["gitBlob"], "Metadata Git blob mismatch: " + name)
        mutable_hashes[name] = binding["sha256"]
    pinned_inputs = {**EXPECTED, **mutable_hashes}
    for name, digest in pinned_inputs.items():
        checked_bytes(stage, name, digest)
    final = decision["finalReport"]
    require(isinstance(final, dict) and set(final) == {"path", "sha256"}, "Missing final-report binding")
    require(final["path"].startswith(OWN_EVIDENCE), "Final report must have an owned evidence path")
    checked_bytes(stage, final["path"], final["sha256"])
    require(final["path"] not in {MILESTONES, AUDIT}, "Cyclic final-report binding")
    manifest = json.loads((stage / MANIFEST).read_bytes())
    require(manifest["action"] == ACTION and len(manifest["roots"]) == 56 and len(manifest["audits"]) == 1,
            "Unexpected accepted root inventory")
    owned = [name.replace(".", "/") + ".lean" for name in manifest["roots"] + manifest["audits"]]
    require(len(set(owned)) == 57 and all(name.startswith(PREFIX) for name in owned), "Invalid owned roots")
    hashes = decision["ownedSourceSha256"]
    require(isinstance(hashes, dict) and set(hashes) == set(owned), "Acceptance must bind exactly all 57 owned sources")
    for name, digest in hashes.items():
        checked_bytes(stage, name, digest)
    reviews = decision["reviewFiles"]
    require(isinstance(reviews, dict), "reviewFiles must be a path-to-SHA256 map")
    for name, digest in reviews.items():
        require(name.startswith("evidence/continuation-equation-continuity-830f/"), "Unowned review path: " + name)
        checked_bytes(stage, "blueprint/" + name, digest)
    append_hash(reviews, final["path"].removeprefix("blueprint/"), final["sha256"])

    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("accepted_blueprint_builder_830f", stage / "blueprint/build.py")
    build = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(build)
    data0 = json.loads((stage / MILESTONES).read_bytes())
    audit0 = json.loads((stage / AUDIT).read_bytes())
    catalogue0 = json.loads((stage / CATALOGUE).read_bytes())
    require(audit0["schema"] == "jain-first.complete-blueprint-source-audit.v1", "Unknown source-audit schema")
    nodes0 = {n["id"]: n for n in data0["nodes"]}
    require(len(nodes0) == len(data0["nodes"]) and ACTION in nodes0, "Invalid node inventory")
    node0 = nodes0[ACTION]
    catalogue_nodes0 = {n["id"]: n for n in catalogue0["nodes"]}
    require(len(catalogue_nodes0) == len(catalogue0["nodes"]), "Duplicate catalogue node")
    require(set(nodes0) <= catalogue_nodes0.keys(), "Catalogue omits an active node")
    require(all(catalogue_nodes0[key] == value for key, value in nodes0.items()),
            "The original active catalogue and milestones differ")
    original = json.loads((stage / (PREFIX + "original-action.json")).read_bytes())
    require(node0 == original, "Original action drifted; explicit reconciliation is required")
    require(build.reviewed_action_digest(node0) == OLD_ACTION_DIGEST, "Original action digest mismatch")
    require(audit0["activeContracts"][ACTION]["nodeSha256"] == OLD_ACTION_DIGEST, "Own active contract drifted")
    require(RECORD not in audit0, "Owned acceptance record already exists")
    require(all(nodes0[n]["status"] == "proved" for n in node0["needs"]), "An original prerequisite is unfinished")
    require(audit0["statusCounts"] == dict(Counter(n["status"] for n in data0["nodes"])), "Stale global counts")
    build.validate_action_inputs(data0)
    build.validate_source_review(copy.deepcopy(data0))
    lock = json.loads((stage / "blueprint/frozen.lock.json").read_bytes())
    for name, digest in lock["files"].items():
        checked_bytes(stage, "blueprint/" + name, digest)
    require(build.structure(data0) == json.loads((stage / "blueprint/frozen.json").read_bytes()), "Frozen structure mismatch")

    data = copy.deepcopy(data0)
    audit = copy.deepcopy(audit0)
    catalogue = copy.deepcopy(catalogue0)
    node = next(n for n in data["nodes"] if n["id"] == ACTION)
    node["status"] = "proved"
    node["files"] = list(dict.fromkeys(node["files"] + owned))
    node["evidence"] = (
        "Proved for all nine original paper cases by paperContinuousFrames and "
        "continuousRetainedPaperFrames_continuous. One choice in the original RetainedPaperFrames "
        "type jointly retains full-fibre readout naturality, continuity of the actual equation-jet "
        "background and offset, and, at every finite base neck, original-weight and trace-preserving "
        "source gauges with identity base and fixed identity target. The original tube readout is "
        "native-continuous on the same fixed positive source ball on which the original equation "
        "and its full state Frechet derivative vary continuously in uniform norm. Green original "
        "run 48302958398, attempt 1, checked 57 fresh roots including Audit with six companions each; "
        "the exhaustive audit covers 365 public closed types and 1599 actual-origin declarations "
        "(811 private, 56 origins), using only propext, Classical.choice and Quot.sound. Independent "
        "original-action, manuscript, complete-type and integration reviews: " + final["path"] +
        ". Only this equation-continuity action is promoted. The old named selector wrappers, "
        "phase/correction applications and infinite-neck attachment remain separate consumers."
    )
    catalogue_index = next(i for i, n in enumerate(catalogue["nodes"]) if n["id"] == ACTION)
    catalogue["nodes"][catalogue_index] = copy.deepcopy(node)
    contract = audit["activeContracts"][ACTION]
    contract["nodeSha256"] = build.reviewed_action_digest(node)
    require(RECORD not in contract["reviewBasis"], "Duplicate review basis")
    contract["reviewBasis"].append(RECORD)
    for short, declaration, purpose in CHECKS:
        path = short if "/" in short else PREFIX + short
        source = safe(stage, path).read_text()
        pattern = r"^\s*(?:(?:noncomputable|private|protected)\s+)*(?:def|theorem|abbrev|structure|class)\s+" + re.escape(declaration) + r"(?=$|\s|[:({\[])"
        found = [i for i, line in enumerate(source.splitlines(), 1) if re.search(pattern, line)]
        require(len(found) == 1, "Ambiguous/missing declaration anchor: " + path + ":" + declaration)
        contract["sourceChecks"].append({"path": path, "declaration": declaration, "line": found[0],
                                         "materialHypotheses": purpose, "role": "statement"})
    additions = {**hashes, MANIFEST: EXPECTED[MANIFEST],
                 PREFIX + "original-action.json": EXPECTED[PREFIX + "original-action.json"],
                 PREFIX + "CONTRACT.md": EXPECTED[PREFIX + "CONTRACT.md"]}
    additions.update({"blueprint/" + name: digest for name, digest in reviews.items()})
    for check in contract["sourceChecks"]:
        path = check["path"]
        if path not in audit["sourceSha256"] and path not in additions:
            raise ValueError("A checked support lacks its prior immutable source binding: " + path)
    for name, digest in additions.items():
        checked_bytes(stage, name, digest)
        append_hash(audit["sourceSha256"], name, digest)
    for name, digest in reviews.items():
        append_hash(audit["reviewFiles"], name, digest)
    before_counts = dict(Counter(n["status"] for n in data0["nodes"]))
    after_counts = dict(Counter(n["status"] for n in data["nodes"]))
    audit["statusCounts"] = after_counts
    audit[RECORD] = {
        "date": "2026-12-09", "action": ACTION, "statusChange": "open -> proved",
        "proofSourceCommit": PROOF, "checkedIntegrationCommit": CHECKED,
        "integrationBaseCommit": base["main"], "prospectiveIntegrationInputTree": base["prospectiveInputTree"],
        "acceptance": final["path"].removeprefix("blueprint/"), "acceptanceSha256": final["sha256"],
        "originalAction": {"path": PREFIX + "original-action.json", "sha256": EXPECTED[PREFIX + "original-action.json"]},
        "contract": {"path": PREFIX + "CONTRACT.md", "sha256": EXPECTED[PREFIX + "CONTRACT.md"]},
        "officialRun": {"id": 48302958398, "attempt": 1,
                        "url": "https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48302958398"},
        "artifact": {"id": 16288050965, "originalZipBytes": 29499366,
                     "originalZipSha256": "8db05124dc0728c3e11c62868eb9bbb6d7bded7151f653d616c0022421de4482",
                     "innerArchiveSha256": "842d882d1c95ab03258f4e586111175bc04878a1042240fc49aad6f2603c5ad5"},
        "freshRoots": 57, "freshOutputCompanions": 342,
        "auditTotals": {"declarations": 1599, "origins": 56, "private_declarations": 811,
                        "required_public_heads": 365, "recursive_axioms": ["Classical.choice", "Quot.sound", "propext"]},
        "sourceSha256": hashes, "statusCountsBefore": before_counts, "statusCountsAfter": after_counts,
        "originalStatementAndAssumptionsPreserved": True, "sameRetainedWitnesses": True,
        "nodesAdded": 0, "nodesRemoved": 0, "arrowsAdded": 0, "arrowsRemoved": 0,
        "normalBlueprintBuildRequired": True,
        "scope": "Only the original finite-neck equation-continuity action. No old-selector equality, corrected-state/regional adapter, phase/correction theorem, infinite-neck extension or full conjecture promotion.",
    }
    require(build.structure(data) == build.structure(data0), "Forbidden structure change")
    require(data["meta"] == data0["meta"], "Forbidden metadata change")
    for old, new in zip(data0["nodes"], data["nodes"]):
        if old["id"] != ACTION:
            require(old == new, "Peer node changed: " + old["id"])
        else:
            require({k: v for k, v in old.items() if k not in {"status", "files", "evidence"}} ==
                    {k: v for k, v in new.items() if k not in {"status", "files", "evidence"}}, "Original statement changed")
    require({k: v for k, v in catalogue.items() if k != "nodes"} ==
            {k: v for k, v in catalogue0.items() if k != "nodes"}, "Catalogue metadata changed")
    require(len(catalogue["nodes"]) == len(catalogue0["nodes"]), "Catalogue node count changed")
    for old, new in zip(catalogue0["nodes"], catalogue["nodes"]):
        require(old["id"] == new["id"], "Catalogue order or identity changed")
        require(new == (node if old["id"] == ACTION else old), "Peer catalogue record changed")
    for key, value in audit0.items():
        if key not in {"activeContracts", "sourceSha256", "reviewFiles", "statusCounts"}:
            require(audit[key] == value, "Peer/historical audit record changed: " + key)
    require(set(audit) == set(audit0) | {RECORD}, "Unexpected audit record")
    for key, value in audit0["activeContracts"].items():
        if key != ACTION:
            require(audit["activeContracts"][key] == value, "Peer active contract changed: " + key)
    for mapping in ("sourceSha256", "reviewFiles"):
        require(all(audit[mapping][key] == value for key, value in audit0[mapping].items()), "Prior hash overwritten")
    require(audit["activeNodeCount"] == len(data["nodes"]) and
            audit["activeEdgeCount"] == sum(len(n["needs"]) for n in data["nodes"]), "Graph counts changed")
    require(set(audit["activeContracts"]) == {n["id"] for n in data["nodes"]}, "Incomplete active contracts")
    required = {p for n in data["nodes"] for p in n["files"]}
    required |= {c["path"] for v in audit["activeContracts"].values() for c in v["sourceChecks"]}
    require(required <= audit["sourceSha256"].keys(), "Missing final citation hashes")
    build.validate_action_inputs(data)
    for name, digest in pinned_inputs.items():
        checked_bytes(stage, name, digest)
    outputs = {MILESTONES: serialized(data), AUDIT: serialized(audit), CATALOGUE: serialized(catalogue)}
    report = {
        "schema": "continuation-equation-continuity.blueprint-candidate.830f/v1",
        "action": ACTION, "base_snapshot": base, "acceptanceInputSha256": sha(input_bytes),
        "finalReport": final, "onlyChangedNodeFields": ["status", "files", "evidence"],
        "identicalOwnedNodeMirroredInCatalogue": True, "allOtherCatalogueRecordsPreserved": True,
        "priorPeerRecordsAndHashesPreserved": True, "frozenStructurePreserved": True,
        "inputStageModified": False, "ordinaryBuildExecuted": False, "remoteWrites": False,
        "statusCountsBefore": before_counts, "statusCountsAfter": after_counts,
        "ownNodeDigest": contract["nodeSha256"],
        "inputs": pinned_inputs, "outputs": {name: sha(value) for name, value in outputs.items()},
        "requiredNextStep": "Root applies only these candidate files to the actual staged tree, runs unchanged python3 blueprint/build.py without freeze/relayout, verifies source/frozen-layout/header/index invariants and performs latest-main CAS before publication.",
    }
    out.mkdir(parents=True, exist_ok=False)
    for name, value in outputs.items():
        target = safe(out, name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(value)
    (out / "candidate-report.json").write_bytes(serialized(report))
    print(json.dumps({"candidateDirectory": str(out), "report": report}, ensure_ascii=False))

if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, AssertionError, json.JSONDecodeError) as error:
        print("No accepted blueprint candidate produced: " + str(error), file=sys.stderr)
        raise SystemExit(2)
