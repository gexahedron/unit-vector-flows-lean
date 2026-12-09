#!/usr/bin/env python3
"""Prepare and verify one explicitly authorized structural dependency correction.

This is a separate helper derived from the preserved reconstruction 3ea7b1d4.
It writes only fresh external snapshots/overlays/reports. It cannot apply files,
run a compiler or the blueprint builder, change refs, or grant proof acceptance.
The normal unchanged blueprint builder must run after the reviewed overlay is
applied by the publisher; verification checks the exact resulting file scope.
"""
from __future__ import annotations
import argparse
from collections import Counter
import copy
import hashlib
import gzip
import io
import re
import json
from pathlib import Path
import subprocess

ACTION = "cylindrical-comparison--autonomous-continuation-weights"
BROADER = "capped-weights--continuation-moving-track-labels"
PROOF = "64249185c6924e54ab153103e1688ec4a5a0ea0d"
PROOF_TREE = "7d1726b6d7281e35fbdc07643c663a1911e01eef"
KEY = "autonomousContinuationWeights6c82"
FILES = ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
         "blueprint/evidence/complete-source-audit.json"]
ORIGINAL = "blueprint/evidence/autonomous-continuation-weights-6c82/original-action.json"
BUILDER = "blueprint/build.py"
BUILDER_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
PROTECTED = ["blueprint/frozen.json", "blueprint/frozen_layout.json",
             "blueprint/frozen.lock.json", "blueprint/layout_areas.json", BUILDER]
OWNED = {
    "JainFirst/Unconditional/CylindricalAutonomousContinuationWeights/UpperTransport.lean": "2f3aa905008236cf9ed8a8e9431b10e059a4066a7457d7fafae2fd0d79f845ef",
    "JainFirst/Unconditional/CylindricalAutonomousContinuationWeights/View.lean": "822cf69e10c15fa85f5e50c0edbcf331a83a1c5e744bbddc001d417d88e65788",
    "JainFirst/Unconditional/CylindricalAutonomousContinuationWeights/Class.lean": "e805d9570f2559efcf17916718ce3225d55ac9de1bf674c96b39e1fe4b9b05ba",
    "JainFirst/Unconditional/CylindricalAutonomousContinuationWeights/Evaluation.lean": "e208f61685974c3257427b826f22b148961919f3fb643e20b393dd3cc6102c2a",
    "JainFirst/Unconditional/CylindricalAutonomousContinuationWeights/Retained.lean": "bf2744611c890e755091494d86c31a7bc1698235db6f1658f2a58694683fa08b",
    "JainFirst/Unconditional/AutonomousContinuationWeights/Matrix.lean": "7ce3c046da46c4f76202db7480a17cc3016ffedf116a8e92ee16e3072f65e481",
    "JainFirst/Unconditional/AutonomousContinuationWeights/Consumer.lean": "1337355eceb235bb56b921ad1c584c3eac1b65200e9e87ade6428f325080b7d4",
    "JainFirst/Unconditional/AutonomousContinuationWeights/Audit.lean": "1d1560326ea8f9681db37a578577f75a1f37a315f8f7428b68713466514ca4e1",
}

EVIDENCE = "blueprint/evidence/autonomous-continuation-weights-6c82/"
ARCHIVE = EVIDENCE + "structural-refreeze-before/"
REVISION_RECORD = EVIDENCE + "structural-revision.json"
FINAL_REVIEW_NAME = "final-original-contract-review.json"
EDGE = BROADER + "->" + ACTION
FROZEN = ["blueprint/frozen.json", "blueprint/frozen_layout.json",
          "blueprint/frozen.lock.json", "blueprint/layout_areas.json"]
GENERATED = ["blueprint/index.html", "blueprint/dependency_graph.svg"]
EXACT_OUTPUTS = set(FILES + FROZEN[:3] + [ARCHIVE + "original-action.json"]
                    + [ARCHIVE + Path(n).name for n in FROZEN] + [REVISION_RECORD])
CLOSURE_SHA = "e0e68a30b76d041d04ee58706d9181b367a1157d04de7d89d08af25736ecc1e8"
REVIEWER_SHA = "59539f1213f1c23c6139484901eb45a0e0d0caecc2568c8024a816db10d67879"
BASE_REVIEWER_SHA = "3d69f4fa269ac74c51b0f31ec192c1293abcdcc363c005e84eff737b5c2e90df"
CONTROLS = ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
            "ci/lean/contributions/autonomous-continuation-weights-6c82.json",
            "tools/lean/ci.py", "tools/lean/lean_gate.py"]
SUPPORT = {
    "JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Geometry.lean": "8019ed199f8f5f49b4eb74437c059a7916db884a4e8fe40f57f7c04bc18efc57",
    "JainFirst/Unconditional/ContinuationMovingCoefficientLabels/NativeView.lean": "f2ab5454e3ba4d4613b1cb67be76ff3cab2abcc18cad9a5065b885c62708c672",
}
PINNED_SOURCES = {**OWNED, **SUPPORT}
EXPECTED_PRODUCER = {'commit': '744c6536cb06e1efc184e710bc6bf053339de66e', 'tree': '960ff04676faa3ea55f2ec326a3bb76d97f3edba', 'parent': '999c287f334063426a6133a1c684ef215cc44d09', 'run': 48219482730, 'attempt': 1, 'workflow_id': 446290296, 'job': 148015680289, 'artifact_name': 'autonomous-weights-cached-raw-6c82-48219482730-1', 'files': {'.github/workflows/autonomous-weights-cached-check-6c82.yml': '161af29941accbe9998bd2dc04fe7a47e559d2f3d9a1cac1fc00ba16e1a803fa', 'tools/lean/autonomous_weights_cached_check_6c82.py': 'f7856160d43309030e08bab8f8abe058acb2e671caee0acb05707052c7949877'}, 'required_steps': ['Check out the workflow controller', 'Check out the exact designated proof source', 'Install the pinned Lean toolchain', 'Obtain the historical source tree for input comparison', 'Authenticate and restore the exact successful common checkpoint', 'Restore locked package sources and official mathlib cache', 'Qualify sources and permit only the observed bounded cache frontier', 'Plan exactly seven implementation roots and their exhaustive audit', 'Run unchanged common incremental and fresh eight-root checks', 'Package raw fresh evidence without the borrowed cache', 'Publish compact raw evidence and cache qualification']}
USER_REQUEST = 'Formalize the biggest unclaimed gap closest to the paper. Coordinate with the other agents, use subagents, reuse compiled caches, and save progress early. Keep the mathematics faithful to the paper and report any mismatch. You may commit, push, merge, and publish build evidence in our repository.'
DEPENDENCY_REASON = 'Remove only the dependency from cylindrical-comparison--autonomous-continuation-weights to capped-weights--continuation-moving-track-labels after accepted evidence for the complete original action. The exact autonomous lower inclusion is proved directly by physicalProfile_subset_movingCoefficientLower and endpointStripCoefficientView, then signed-square naturality and the same installed evaluation give both original retained weights. The stronger selected K/H_tau application remains Open. Preserve the original statement, title and assumptions verbatim, every other node, all node positions and all surviving arrow geometry.'
AUTHORIZATION = {"request": USER_REQUEST, "scope": "single-original-action-one-edge-refreeze",
                 "repository_rule": "AGENTS.md:25; blueprint/build.py:99-101,125-126",
                 "reason": DEPENDENCY_REASON}
FREEZE_REASON = "User's current authorized formalization/publication task: " + USER_REQUEST + " Reviewed structural correction: " + DEPENDENCY_REASON

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def read(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=pairs)

def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def revision(repo, name):
    return git(repo, "rev-parse", "--verify", name + "^{commit}").decode().strip()

def external(repo, target):
    target = target.resolve()
    require(not target.is_relative_to(repo.resolve()) and not target.exists(),
            "Output must be a fresh external directory")
    return target

def own_node(document):
    matches = [n for n in document["nodes"] if n["id"] == ACTION]
    require(len(matches) == 1, "Original action missing or duplicated")
    return matches[0]

def node_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    record = {k: v for k, v in node.items() if k not in generated}
    return sha(json.dumps(record, ensure_ascii=False, sort_keys=True).encode())

def contract(node):
    return {k: v for k, v in node.items() if k not in {"status", "files", "evidence", "needs"}}

def protected_ids(repo, commit):
    result = {}
    for name in PROTECTED:
        oid = git(repo, "rev-parse", commit + ":" + name).decode().strip()
        local = repo / name
        if local.exists():
            require(local.is_file() and blob(local.read_bytes()) == oid,
                    "Materialized protected input differs from the intended commit: " + name)
        result[name] = oid
    return result

def inspect_inputs(repo, commit):
    require(sha(git(repo, "show", commit + ":" + BUILDER)) == BUILDER_SHA,
            "Actual blueprint builder changed; review this reconstruction before reuse")
    result = {}
    for name in FILES:
        raw = git(repo, "show", commit + ":" + name)
        value = json.loads(raw, object_pairs_hook=pairs)
        require(encode(value) == raw, "Unexpected metadata serialization; avoid unrelated textual changes")
        local = repo / name
        if local.exists():
            require(local.read_bytes() == raw, "Uncommitted metadata change: " + name)
        result[name] = {"raw": raw, "value": value, "sha256": sha(raw), "git_blob": blob(raw)}
    return result

def snapshot(args):
    repo = args.repo.resolve()
    commit = revision(repo, args.commit)
    require(commit == revision(repo, "HEAD"), "Snapshot the intended publication checkout's actual HEAD")
    target = external(repo, args.out)
    inputs, frozen = inspect_inputs(repo, commit), protected_ids(repo, commit)
    original = git(repo, "show", PROOF + ":" + ORIGINAL)
    require(git(repo, "rev-parse", PROOF + "^{tree}").decode().strip() == PROOF_TREE, "Proof source tree differs")
    target.mkdir(parents=True)
    for name, row in inputs.items():
        dest = target / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(row["raw"])
    (target / "original-action.json").write_bytes(original)
    record = {"schema": "jain-6c82-explicit-structural-snapshot/v1", "accepted": False,
              "commit": commit, "tree": git(repo, "rev-parse", commit + "^{tree}").decode().strip(),
              "inputs": {n: {k: r[k] for k in ["sha256", "git_blob"]} for n, r in inputs.items()},
              "original_action_sha256": sha(original), "protected_git_blobs": frozen,
              "helper_sha256": sha(Path(__file__).read_bytes()), "builder_sha256": BUILDER_SHA}
    (target / "snapshot.json").write_bytes(encode(record))
    print(json.dumps({"snapshot": str(target), "commit": commit, "accepted": False}))

def prepare(args):
    repo = args.repo.resolve()
    inputs_dir = args.inputs.resolve()
    snap = read(inputs_dir / "snapshot.json")
    commit = revision(repo, "HEAD")
    require(commit == snap["commit"] and snap["helper_sha256"] == sha(Path(__file__).read_bytes()),
            "Publication HEAD/helper changed; take a fresh snapshot")
    current = inspect_inputs(repo, commit)
    require(protected_ids(repo, commit) == snap["protected_git_blobs"], "Protected inputs changed")
    for name, row in current.items():
        require(sha((inputs_dir / name).read_bytes()) == snap["inputs"][name]["sha256"] == row["sha256"]
                and blob(row["raw"]) == snap["inputs"][name]["git_blob"], "Metadata snapshot changed")
    original_bytes = git(repo, "show", PROOF + ":" + ORIGINAL)
    require(sha(original_bytes) == snap["original_action_sha256"]
            and original_bytes == (inputs_dir / "original-action.json").read_bytes(), "Original action capture differs")
    original = json.loads(original_bytes)
    before = [current[n]["value"] for n in FILES]
    milestones, catalogue, receipt = copy.deepcopy(before)
    live, catalogued = own_node(milestones), own_node(catalogue)
    require(live == catalogued and contract(live) == contract(original) and live["needs"] == original["needs"]
            and live["needs"] == ["end-blocks", BROADER, "trace-character", "lower-cylinder-weight"],
            "Original mathematical contract or exact dependency list changed")
    require(live["status"] == "open" and not live.get("conditionalOn"), "Original action status/premises differ")
    broader = [n for n in milestones["nodes"] if n["id"] == BROADER]
    require(len(broader) == 1 and broader[0]["status"] == "open", "Broader prerequisite status changed; review the status explanation")
    require(receipt["activeContracts"][ACTION]["nodeSha256"] == node_digest(live), "Existing source-audit binding differs")
    request, verified = read(args.request), read(args.verification)
    require(set(request) == {"action", "status", "evidence", "appendFiles", "reviewBasis", "appendSourceChecks", "reviewRecord", "authorization"},
            "Only the scoped structural-publication request fields are allowed")
    require(request["action"] == ACTION and request["status"] == "proved"
            and request["authorization"] == AUTHORIZATION, "Only this explicitly authorized original action may be changed")
    require(request["appendFiles"] == list(OWNED) and request["reviewBasis"] == KEY, "Exact eight-source ownership/basis differs")
    require(isinstance(request["evidence"], str) and request["evidence"].strip()
            and not request["evidence"].startswith("PENDING ACTUAL ACCEPTANCE"), "Missing actual evidence text")
    require(verified.get("accepted") is True
            and verified.get("status") == "full-autonomous-coefficient-theorem-evidence-accepted"
            and verified.get("blueprint_status") == "open"
            and verified["source"]["proof_head"] == PROOF
            and verified["source"]["checked_commit"] == PROOF
            and verified["source"]["proof_tree"] == verified["source"]["checked_tree"] == PROOF_TREE
            and verified["source"]["original_action_unchanged"] is True
            and verified["reviewer_sha256"] == REVIEWER_SHA and verified["base_reviewer_sha256"] == BASE_REVIEWER_SHA
            and verified["producer"] == EXPECTED_PRODUCER,
            "Actual accepted original-source evidence is required before preparing publication")
    record = request["reviewRecord"]
    require(record["action"] == ACTION and record["status"] == "proved"
            and record["proofSource"] == PROOF and record["proofTree"] == PROOF_TREE
            and record["independentEvidenceReviewAccepted"] is True
            and record["independentEvidenceReviewSha256"] == sha(args.verification.read_bytes())
            and record["acceptance"] == "accepted-original-autonomous-weight-action"
            and record["templateState"] == "finalized-from-actual-accepted-evidence"
            and not record.get("pendingInputs")
            and re.fullmatch(r"[0-9a-f]{64}", record.get("finalSourceReviewSha256") or ""), "Review record still pending or does not bind the actual accepted report")
    source_fingerprint = source_inventory(repo, args.source_closure)
    packet = packet_binding(args.packet_root, verified, sha(args.verification.read_bytes()))
    final_review = bind_final_contract_review(args.packet_root, verified,
                      sha(args.verification.read_bytes()), sha(original_bytes))
    require(record["finalSourceReviewSha256"] == final_review["sha256"],
            "Final original-contract digest does not bind the actual adjacent reviewed file")
    require(record["selectedPacketInventorySha256"] == packet["inventory_sha256"]
            and record["structuralRevision"] == {"removedDependency": BROADER, "originalContractVerbatim": True,
                "allOtherNodesPreserved": True, "allPositionsAndSurvivingGeometryPreserved": True},
            "Actual packet or intended structural scope differs")
    inventory = record["sourceInventory"]
    require(len(inventory) == len(OWNED)
            and {row["path"]: row["sha256"] for row in inventory} == OWNED,
            "Review record does not describe the exact eight owned sources")
    bindings = {
        "freshRoots": len(verified["strict_order"]), "origins": verified["audit"]["origins"],
        "declarations": verified["audit"]["declarations"], "privateDeclarations": verified["audit"]["private"],
        "requiredPublicHeads": verified["audit"]["required_public"],
        "ownedOutputCompanionsRehashed": verified["actual_owned_output_companions_rehashed"],
        "rawDirectImportFileEntries": verified["raw_direct_import_file_entries"],
        "distinctAxioms": verified["audit"]["distinct_axioms"],
    }
    require(all(record[k] == v for k, v in bindings.items()), "Observed counts do not match the actual accepted report")
    for key, field in [("run", "run"), ("attempt", "attempt"), ("job", "job"), ("workflowId", "workflow_id"),
                       ("controllerCommit", "commit"), ("controllerTree", "tree")]:
        require(record[key] == verified["producer"][field], "Producer identity differs: " + key)
    require(all(record["artifact"][k] == verified["artifact"][k] for k in ["id", "bytes", "digest"]), "Artifact identity differs")
    require(record["artifact"]["completeOriginalCompactPacketPreserved"] is True
            and record["artifact"]["actualDownloadedZipRehashed"] is True, "Original durable ZIP preservation is not complete")
    require(record["supportSourceInventory"] == [{"path": n, "sha256": h} for n, h in SUPPORT.items()],
            "The directly proved autonomous inclusion support differs")
    for name, expected in PINNED_SOURCES.items():
        raw = git(repo, "show", PROOF + ":" + name)
        require(sha(raw) == expected and (repo / name).read_bytes() == raw
                and (name in SUPPORT or verified["source"]["source_sha256"][name] == expected), "Reviewed source drift: " + name)
        require(name not in receipt["sourceSha256"] or receipt["sourceSha256"][name] == expected,
                "Existing source receipt conflicts: " + name)
        receipt["sourceSha256"][name] = expected
    checks = request["appendSourceChecks"]
    require(len(checks) == 16 and all(set(c) == {"path", "declaration", "line", "materialHypotheses", "role"} for c in checks),
            "Expected sixteen explicit mathematical/audit/direct-inclusion checks")
    for check in checks:
        require(check["path"] in PINNED_SOURCES and isinstance(check["line"], int) and check["line"] > 0
                and all(isinstance(check[k], str) and check[k].strip() for k in ["declaration", "materialHypotheses", "role"]),
                "Invalid source-check scope")
        lines = (repo / check["path"]).read_text().splitlines()
        require(check["line"] <= len(lines) and check["declaration"] in lines[check["line"]-1],
                "Source-check declaration line differs")
    for node in [live, catalogued]:
        node["status"] = "proved"
        node["needs"] = [n for n in node["needs"] if n != BROADER]
        node["evidence"] = request["evidence"]
        node["files"] += [n for n in OWNED if n not in node["files"]]
    require(receipt["statusCounts"] == dict(Counter(n["status"] for n in before[0]["nodes"]))
            and receipt["activeEdgeCount"] == sum(len(n["needs"]) for n in before[0]["nodes"])
            and receipt["activeNodeCount"] == len(before[0]["nodes"]),
            "Existing live audit counters differ from the baseline; do not repair unrelated drift")
    receipt["statusCounts"]["proved"] += 1
    receipt["statusCounts"]["open"] -= 1
    receipt["activeEdgeCount"] -= 1
    review = receipt["activeContracts"][ACTION]
    review["nodeSha256"] = node_digest(live)
    if KEY not in review["reviewBasis"]:
        review["reviewBasis"].append(KEY)
    for check in checks:
        if check not in review["sourceChecks"]:
            review["sourceChecks"].append(check)
    require(KEY not in receipt and KEY not in catalogue["sourceEvidence"], "Own review key already exists; review before extending it")
    receipt[KEY] = copy.deepcopy(record)
    catalogue["sourceEvidence"][KEY] = copy.deepcopy(record)
    # Undo precisely our allowlisted edits, then require full-object equality.
    restored = copy.deepcopy([milestones, catalogue, receipt])
    for i in [0, 1]:
        node = own_node(restored[i]); previous = own_node(before[i])
        for field in ("status", "needs", "evidence", "files"):
            node[field] = copy.deepcopy(previous[field])
    del restored[1]["sourceEvidence"][KEY]
    restored[2]["activeContracts"][ACTION] = copy.deepcopy(before[2]["activeContracts"][ACTION])
    for name in PINNED_SOURCES:
        if name in before[2]["sourceSha256"]:
            restored[2]["sourceSha256"][name] = before[2]["sourceSha256"][name]
        else:
            del restored[2]["sourceSha256"][name]
    del restored[2][KEY]
    for field in ("statusCounts", "activeEdgeCount"):
        restored[2][field] = copy.deepcopy(before[2][field])
    require(restored == before, "An unrelated node, review or metadata field changed")
    require(contract(live) == contract(original) and live["status"] == "proved"
            and live["needs"] == [n for n in original["needs"] if n != BROADER], "Original contract/status drift")
    nodes = {n["id"]: n for n in milestones["nodes"]}
    require(all(nodes[n]["status"] == "proved" for n in live["needs"]), "A remaining prerequisite is unfinished")
    reached = set()
    def visit(key):
        if key not in reached:
            reached.add(key)
            for dependency in nodes[key]["needs"]:
                visit(dependency)
    visit(milestones["meta"]["proofRoot"])
    require(reached == set(nodes), "Single-edge correction would leave an unneeded active action")
    extra, structural_record = frozen_overlay(repo, commit, before[0], milestones, request["authorization"],
                                              sha(args.verification.read_bytes()), packet, final_review)
    require(revision(repo, "HEAD") == commit and protected_ids(repo, commit) == snap["protected_git_blobs"],
            "Source checkout changed during preparation")
    final_inputs = inspect_inputs(repo, commit)
    require(all(final_inputs[n]["sha256"] == current[n]["sha256"] for n in FILES)
            and source_inventory(repo, args.source_closure) == source_fingerprint
            and read(args.request) == request
            and sha(args.verification.read_bytes()) == record["independentEvidenceReviewSha256"]
            and bind_final_contract_review(args.packet_root, verified,
                    sha(args.verification.read_bytes()), sha(original_bytes)) == final_review,
            "Publication inputs changed during preparation")
    out = external(repo, args.out)
    require(not out.is_relative_to(inputs_dir) and not out.is_relative_to(args.packet_root.resolve()),
            "Overlay must be separate from its snapshot and durable packet")
    out.mkdir(parents=True)
    outputs = {}
    for name, value in zip(FILES, [milestones, catalogue, receipt]):
        raw = encode(value); dest = out / name; dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(raw)
        outputs[name] = {"bytes": len(raw), "sha256": sha(raw), "git_blob": blob(raw)}
    for name, raw in extra.items():
        dest = out / name; dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(raw)
        outputs[name] = {"bytes": len(raw), "sha256": sha(raw), "git_blob": blob(raw)}
    require(set(outputs) == EXACT_OUTPUTS, "Unexpected structural output inventory")
    prepared = {"schema": "jain-6c82-explicit-single-edge-overlay/v1", "scope": "reviewable-structural-refreeze-external-overlay",
                "action": ACTION, "status": "proved", "base_commit": commit,
                "helper_sha256": sha(Path(__file__).read_bytes()), "source_inventory": source_fingerprint,
                "packet": packet, "authorization": request["authorization"],
                "final_original_contract_review": final_review,
                "verification_sha256": sha(args.verification.read_bytes()), "outputs": outputs,
                "protected_git_blobs": snap["protected_git_blobs"], "all_other_nodes_and_fields_preserved": True,
                "source_acceptance_derived_from_actual_report": True, "actual_blueprint_builder_run": False,
                "repository_files_applied": False, "remote_writes": False}
    (out / "preparation.json").write_bytes(encode(prepared))
    print(json.dumps({"overlay": str(out), "action": ACTION, "status": "proved", "builder_run": False}))

def source_inventory(repo, closure_path):
    raw = closure_path.read_bytes()
    require(len(raw) <= 4 * 1024 * 1024, "Source closure input is unexpectedly large")
    if closure_path.suffix == ".gz":
        with gzip.GzipFile(fileobj=io.BytesIO(raw)) as stream:
            raw = stream.read(4 * 1024 * 1024 + 1)
    require(sha(raw) == CLOSURE_SHA, "The original 1799-source closure changed")
    closure = json.loads(raw, object_pairs_hook=pairs)
    require(len(closure) == 1799, "Unexpected original closure cardinality")
    expected = {name.replace(".", "/") + ".lean": row["source_sha256"]
                for name, row in closure.items()}
    for name, digest in OWNED.items():
        require(name not in expected or expected[name] == digest, "Adopted source changed")
        expected[name] = digest
    require(len(expected) == 1802, "Combined original/current source closure differs")
    require(all(expected[name] == digest for name, digest in SUPPORT.items()), "Direct inclusion support differs")
    for name in CONTROLS:
        expected[name] = sha(git(repo, "show", PROOF + ":" + name))
    for name, digest in expected.items():
        path = repo / name
        require(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == digest,
                "Integration source/control changed after the accepted proof: " + name)
    return {"source_count": 1802, "controls": len(CONTROLS),
            "sha256_of_path_hash_map": sha(encode(expected)), "original_closure_sha256": CLOSURE_SHA}


def bind_final_contract_review(packet_root, verified, verification_sha, original_action_sha):
    path = packet_root.resolve() / FINAL_REVIEW_NAME
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= 2 * 1024 * 1024,
            "The actual adjacent final original-contract review is missing")
    raw = path.read_bytes()
    review = json.loads(raw, object_pairs_hook=pairs)
    canonical = (json.dumps(review, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()
    require(raw == canonical, "Final original-contract review is not canonical JSON")
    require(review["schema"] == "jain-6c82-final-original-contract-review/v1"
            and review["verdict"] == "pass" and review["action"] == ACTION
            and review["proof_commit"] == PROOF and review["proof_tree"] == PROOF_TREE
            and review["accepted_evidence_report_sha256"] == verification_sha
            and review["artifact"] == verified["artifact"]
            and review["original_action_sha256"] == original_action_sha
            and review["complete_public_type_sha256"] == verified["audit"]["complete_public_type_sha256"]
            and len(review["complete_public_type_sha256"]) == 21
            and review["removed_dependency"] == BROADER,
            "Final contract review does not bind the actual proof, original action, artifact and all21 full types")
    for field in ("full_original_contract", "original_assumptions_preserved", "same_selected_witnesses",
                  "no_added_finiteness_or_normalization_premise", "autonomous_inclusion_proved_directly",
                  "broader_selected_family_action_not_assumed"):
        require(review[field] is True, "Final original-contract review did not establish: " + field)
    require(isinstance(review["findings"], str) and review["findings"].strip(), "Missing substantive final review findings")
    return {"path": EVIDENCE + FINAL_REVIEW_NAME, "sha256": sha(raw),
            "accepted_evidence_report_sha256": verification_sha,
            "original_action_sha256": original_action_sha,
            "complete_public_type_sha256": review["complete_public_type_sha256"]}


def packet_binding(root, verified, verification_sha):
    root = root.resolve()
    raw = (root / "packet-inventory.json").read_bytes()
    require(len(raw) <= 191 * 1024, "Packet inventory exceeds the reviewed transport bound")
    packet = json.loads(raw, object_pairs_hook=pairs)
    require(packet["schema"] == "jain-6c82-compact-publication/v3"
            and packet["state"] == "complete-actual-inputs"
            and packet["acceptance_scope"] == "transport-only-no-proof-acceptance"
            and packet["proof_commit"] == PROOF and packet["producer"] == verified["producer"],
            "Packet is pending or belongs to a different proof/producer")
    artifact = verified["artifact"]
    require(all(packet["artifact"][k] == artifact[k] for k in ("id", "bytes", "digest"))
            and packet["artifact"]["actual_original_zip_bytes_verified"] is True,
            "Actual packet/provider identity is not bound")
    require(packet["files"]["verification.json"]["state"] == "ready"
            and packet["files"]["verification.json"]["decoded"]["sha256"] == verification_sha,
            "Durable packet does not contain this actual accepted report")
    entry = packet["files"]["raw/provider-compact.zip"]
    require(entry["state"] == "ready" and entry["encoding"] == "identity"
            and entry["decoded"] == {"bytes": artifact["bytes"], "sha256": artifact["digest"][7:]},
            "Complete original provider ZIP is missing or unpinned")
    parts = entry["storage"]
    size = artifact["bytes"]
    require(type(size) is int and 0 < size <= 512 * 1024 * 1024 and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]),
            "Unknown provider ZIP identity")
    split = size > 191 * 1024
    require(len(parts) == (size + 128 * 1024 - 1) // (128 * 1024) if split else len(parts) == 1,
            "Original ZIP storage part count differs")
    total, whole = 0, hashlib.sha256()
    for index, part in enumerate(parts):
        wanted = "raw/provider-compact.zip" + (f".part-{index:05d}" if split else "")
        expected_size = min(128 * 1024, size - index * 128 * 1024) if split else size
        require(part["path"] == wanted and part["bytes"] == expected_size
                and re.fullmatch(r"[0-9a-f]{64}", part["sha256"]), "ZIP part order/boundary differs")
        path = root
        for component in wanted.split("/"):
            path /= component
            require(not path.is_symlink(), "Symlink in original ZIP storage")
        require(path.is_file() and path.stat().st_size == expected_size, "Missing original ZIP bytes")
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            while block := stream.read(1024 * 1024):
                digest.update(block); whole.update(block); total += len(block)
        require(digest.hexdigest() == part["sha256"], "Stored original ZIP part changed")
    require(total == size and whole.hexdigest() == artifact["digest"][7:], "Complete original ZIP digest differs")
    return {"inventory_sha256": sha(raw), "artifact": copy.deepcopy(artifact),
            "complete_original_zip_sha256": whole.hexdigest(), "parts": len(parts)}


def structure(data):
    return {"groups": data["meta"]["groups"],
            "nodes": [{k: n[k] for k in ("id", "title", "group", "needs")} for n in data["nodes"]]}


def layout_groups(node):
    require(set(node) == {"tag", "attributes", "text", "tail", "children"}, "Frozen layout schema changed")
    if node["tag"] == "{http://www.w3.org/2000/svg}g":
        yield node
    for child in node["children"]:
        yield from layout_groups(child)


def group_title(group):
    titles = [x["text"] for x in group["children"] if x["tag"] == "{http://www.w3.org/2000/svg}title"]
    require(len(titles) == 1, "Expected one frozen group title")
    return titles[0]


def remove_only_edge(layout):
    revised = copy.deepcopy(layout)
    found = []
    def search(node, path):
        for index, child in enumerate(node["children"]):
            if (child["tag"] == "{http://www.w3.org/2000/svg}g"
                    and child["attributes"].get("class") == "edge" and group_title(child) == EDGE):
                found.append((path, index, copy.deepcopy(child)))
            search(child, path + [index])
    search(revised, [])
    require(len(found) == 1, "The intended edge is missing or duplicated in the actual frozen layout")
    path, index, removed = found[0]
    parent = revised
    for component in path:
        parent = parent["children"][component]
    del parent["children"][index]
    restored = copy.deepcopy(revised)
    parent = restored
    for component in path:
        parent = parent["children"][component]
    parent["children"].insert(index, removed)
    require(restored == layout, "Something other than the one frozen edge subtree changed")
    before_nodes = {g["attributes"]["id"]: g for g in layout_groups(layout) if g["attributes"].get("class") == "node"}
    after_nodes = {g["attributes"]["id"]: g for g in layout_groups(revised) if g["attributes"].get("class") == "node"}
    before_edges = {group_title(g): g for g in layout_groups(layout) if g["attributes"].get("class") == "edge"}
    after_edges = {group_title(g): g for g in layout_groups(revised) if g["attributes"].get("class") == "edge"}
    require(before_nodes == after_nodes and set(before_edges) == set(after_edges) | {EDGE}
            and all(before_edges[k] == after_edges[k] for k in after_edges),
            "Node positions or surviving arrow geometry changed")
    return revised, {"removed_title": EDGE, "removed_subtree_sha256": sha(encode(removed)),
                     "all_positions_preserved": True, "surviving_geometry_preserved": True,
                     "node_count": len(before_nodes), "edges_before": len(before_edges),
                     "edges_after": len(after_edges), "exact_subtree_reinsertion_recovers_original": True}


def frozen_overlay(repo, commit, before, after, authorization, verification_sha, packet, final_review, require_fresh=True):
    old = {name: git(repo, "show", commit + ":" + name) for name in FROZEN}
    frozen, layout, lock, areas = [json.loads(old[name], object_pairs_hook=pairs) for name in FROZEN]
    require(frozen == structure(before), "Existing frozen inventory does not bind the baseline graph")
    require(set(lock["files"]) == {"frozen.json", "frozen_layout.json", "layout_areas.json"}, "Frozen lock schema differs")
    for name, digest in lock["files"].items():
        require(sha(old["blueprint/" + name]) == digest, "Original frozen file failed its lock")
    require(lock["nodes"] == len(before["nodes"])
            and lock["edges"] == sum(len(n["needs"]) for n in before["nodes"]), "Original frozen counts differ")
    revised_layout, invariants = remove_only_edge(layout)
    require(invariants["node_count"] == lock["nodes"] and invariants["edges_before"] == lock["edges"], "Layout counts differ")
    revised_structure = structure(after)
    restored = copy.deepcopy(revised_structure)
    own_node(restored)["needs"] = list(own_node(frozen)["needs"])
    require(restored == frozen, "Frozen structure changed outside our one dependency edge")
    revised_lock = copy.deepcopy(lock)
    revised_lock["reason"] = FREEZE_REASON
    revised_lock["edges"] -= 1
    result = {"blueprint/frozen.json": encode(revised_structure),
              "blueprint/frozen_layout.json": encode(revised_layout)}
    for name in ("frozen.json", "frozen_layout.json"):
        revised_lock["files"][name] = sha(result["blueprint/" + name])
    result["blueprint/frozen.lock.json"] = encode(revised_lock)
    archived = {ARCHIVE + "original-action.json": encode(own_node(before))}
    archived.update({ARCHIVE + Path(name).name: raw for name, raw in old.items()})
    if require_fresh:
        for name in archived:
            require(subprocess.run(["git", "-C", str(repo), "cat-file", "-e", commit + ":" + name],
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode != 0
                    and not (repo / name).exists(), "Refusing to replace an existing structural history record")
    result.update(archived)
    record = {"schema": "jain-6c82-explicit-single-edge-structural-revision/v1", "action": ACTION,
              "base_commit": commit, "proof_commit": PROOF, "proof_tree": PROOF_TREE,
              "authorization": authorization, "freeze_reason": FREEZE_REASON,
              "independent_evidence_review_sha256": verification_sha, "packet": packet,
              "final_original_contract_review": final_review,
              "original_statement_title_assumptions_verbatim": True,
              "all_other_nodes_preserved": True, "broader_action_status": "open",
              "removed_dependency": BROADER, "remaining_dependencies": own_node(after)["needs"],
              "layout": invariants, "original_node_sha256": node_digest(own_node(before)),
              "updated_node_sha256": node_digest(own_node(after)),
              "live_audit_counters": {"statusCountsBefore": dict(Counter(n["status"] for n in before["nodes"])),
                  "statusCountsAfter": dict(Counter(n["status"] for n in after["nodes"])),
                  "activeEdgeCountBefore": lock["edges"], "activeEdgeCountAfter": revised_lock["edges"],
                  "activeNodeCountUnchanged": lock["nodes"]},
              "archived_originals": {n: {"bytes": len(b), "sha256": sha(b), "git_blob": blob(b)} for n, b in archived.items()},
              "normal_builder_unchanged": BUILDER_SHA,
              "normal_builder_must_run_after_applying_reviewed_overlay": True,
              "ordinary_status_update": False, "visual_relayout_performed": False}
    if require_fresh:
        require(not (repo / REVISION_RECORD).exists(), "Existing structural revision record must not be overwritten")
    result[REVISION_RECORD] = encode(record)
    return result, record


def applied_metadata_scope(repo, commit, snapshot, inputs):
    before, after = [], []
    for name in FILES:
        raw = git(repo, "show", commit + ":" + name)
        require(sha(raw) == snapshot["inputs"][name]["sha256"]
                and blob(raw) == snapshot["inputs"][name]["git_blob"]
                and raw == (inputs / name).read_bytes(), "Original metadata snapshot drifted")
        before.append(json.loads(raw, object_pairs_hook=pairs))
        after.append(read(repo / name))
    original, live = own_node(before[0]), own_node(after[0])
    require(own_node(before[1]) == original and own_node(after[1]) == live
            and contract(live) == contract(original)
            and original["status"] == "open" and live["status"] == "proved"
            and original["needs"] == ["end-blocks", BROADER, "trace-character", "lower-cylinder-weight"]
            and live["needs"] == [n for n in original["needs"] if n != BROADER]
            and live["files"] == original["files"] + [n for n in OWNED if n not in original["files"]],
            "Applied original contract, sole dependency correction, or exact source attachment differs")
    require(after[1]["sourceEvidence"][KEY] == after[2][KEY]
            and after[2][KEY]["proofSource"] == PROOF and after[2][KEY]["status"] == "proved"
            and after[2]["activeContracts"][ACTION]["nodeSha256"] == node_digest(live),
            "Applied source review does not bind the actual original action")
    for name, digest in PINNED_SOURCES.items():
        require(after[2]["sourceSha256"][name] == digest, "Applied source fingerprint differs")
    require(before[2]["statusCounts"] == dict(Counter(n["status"] for n in before[0]["nodes"]))
            and after[2]["statusCounts"] == dict(Counter(n["status"] for n in after[0]["nodes"]))
            and before[2]["activeEdgeCount"] == sum(len(n["needs"]) for n in before[0]["nodes"])
            and after[2]["activeEdgeCount"] == before[2]["activeEdgeCount"] - 1
            and after[2]["activeNodeCount"] == before[2]["activeNodeCount"] == len(before[0]["nodes"]),
            "Applied live audit counters differ from the exact one-node/one-edge correction")
    restored = copy.deepcopy(after)
    for index in (0, 1):
        for field in ("status", "needs", "evidence", "files"):
            own_node(restored[index])[field] = copy.deepcopy(own_node(before[index])[field])
    del restored[1]["sourceEvidence"][KEY]
    restored[2]["activeContracts"][ACTION] = copy.deepcopy(before[2]["activeContracts"][ACTION])
    for name in PINNED_SOURCES:
        if name in before[2]["sourceSha256"]:
            restored[2]["sourceSha256"][name] = before[2]["sourceSha256"][name]
        else:
            del restored[2]["sourceSha256"][name]
    del restored[2][KEY]
    for field in ("statusCounts", "activeEdgeCount"):
        restored[2][field] = copy.deepcopy(before[2][field])
    require(restored == before, "An unrelated node, source review, metadata field, or source fingerprint changed")
    return before[0], after[0]


def verify_applied(args):
    repo, inputs, prepared = args.repo.resolve(), args.inputs.resolve(), args.prepared.resolve()
    report_path = external(repo, args.report)
    require(not report_path.is_relative_to(inputs) and not report_path.is_relative_to(prepared),
            "Scope report must be external to its immutable preparation inputs")
    snap, plan = read(inputs / "snapshot.json"), read(prepared / "preparation.json")
    commit = revision(repo, "HEAD")
    require(commit == snap["commit"] == plan["base_commit"]
            and snap["helper_sha256"] == plan["helper_sha256"] == sha(Path(__file__).read_bytes())
            and set(plan["outputs"]) == EXACT_OUTPUTS
            and plan["authorization"] == AUTHORIZATION, "Publication baseline/helper/scope changed")
    require(source_inventory(repo, args.source_closure) == plan["source_inventory"], "Source integration fingerprint changed")
    for name, row in plan["outputs"].items():
        raw = (prepared / name).read_bytes()
        require(sha(raw) == row["sha256"] and blob(raw) == row["git_blob"]
                and (repo / name).is_file() and not (repo / name).is_symlink()
                and (repo / name).read_bytes() == raw, "Applied overlay differs: " + name)
    for name in (BUILDER, "blueprint/layout_areas.json"):
        require(blob((repo / name).read_bytes()) == snap["protected_git_blobs"][name], "Unchanged blueprint control drifted")
    before, after = applied_metadata_scope(repo, commit, snap, inputs)
    final_review = plan["final_original_contract_review"]
    require(final_review["path"] == EVIDENCE + FINAL_REVIEW_NAME
            and sha((repo / final_review["path"]).read_bytes()) == final_review["sha256"]
            and read(repo / FILES[2])[KEY]["finalSourceReviewSha256"] == final_review["sha256"],
            "The actual final original-contract review changed after preparation")
    exact_extra, _ = frozen_overlay(repo, commit, before, after, AUTHORIZATION,
                                     plan["verification_sha256"], plan["packet"], final_review, require_fresh=False)
    require(all((repo / name).read_bytes() == raw for name, raw in exact_extra.items()),
            "Applied structural history/lock/layout is not the exact one-edge correction")
    expected_paths = set(plan["outputs"]) | set(GENERATED)
    changed = set(git(repo, "diff", "--name-only", "--no-renames", "HEAD").decode().splitlines())
    changed.update(git(repo, "ls-files", "--others", "--exclude-standard").decode().splitlines())
    require(changed == expected_paths, "Unexpected modified/untracked paths, or missing normal builder outputs")
    for name in GENERATED:
        require((repo / name).is_file() and not (repo / name).is_symlink() and (repo / name).stat().st_size > 0,
                "Normal builder output is missing")
    report = {"schema": "jain-6c82-structural-publication-scope-verification/v1", "verified": True,
              "action": ACTION, "base_commit": commit, "proof_commit": PROOF,
              "exact_changed_paths": sorted(changed), "all_other_nodes_preserved": True,
              "original_statement_preserved": True, "original_title_preserved": True,
              "original_assumptions_preserved": True, "all_positions_preserved": True,
              "surviving_geometry_preserved": True, "builder_unchanged": True,
              "source_inventory": plan["source_inventory"], "helper_sha256": sha(Path(__file__).read_bytes()),
              "prepared_overlay_sha256": sha((prepared / "preparation.json").read_bytes()),
              "generated_outputs": {n: sha((repo / n).read_bytes()) for n in GENERATED},
              "normal_builder_exit_code_must_be_recorded_by_caller": True,
              "repository_files_applied_by_helper": False, "remote_writes": False}
    report_path.write_bytes(encode(report))
    print(json.dumps({"verified": True, "report": str(report_path), "exact_changed_paths": sorted(changed)}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    capture = commands.add_parser("snapshot")
    capture.add_argument("--repo", type=Path, required=True)
    capture.add_argument("--commit", default="HEAD")
    capture.add_argument("--out", type=Path, required=True)
    apply = commands.add_parser("prepare")
    for name in ["repo", "inputs", "request", "verification", "source-closure", "packet-root", "out"]:
        apply.add_argument("--" + name, type=Path, required=True)
    validate = commands.add_parser("verify")
    for name in ["repo", "inputs", "prepared", "source-closure", "report"]:
        validate.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    {"snapshot": snapshot, "prepare": prepare, "verify": verify_applied}[args.command](args)

if __name__ == "__main__":
    main()
