#!/usr/bin/env python3
"""Promote the original action with a reviewed three-to-two dependency correction."""
from __future__ import annotations
import argparse
import copy
import gzip
import importlib.util
import sys
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile
from collections import Counter

TARGET = "continuation-homotopies--end-breaking-preglue"
MAIN_BASELINE = "844de0b8beaa113bbe1dacbf871737da4f50b42b"
HELPER = "tools/lean/homotopy_end_preglue_blueprint_helpers_158e49.py"
HELPER_SHA256 = "c17fb8afa4779654ae6c424b31b8dee7d8b2b05114d71ae1132906b739168aff"
PROOF = "03e2ca015909fe867d0acea53cc67f34e4ad63a7"
ACCEPTED_CONTROL = "cda7a7237376afe0c9ca91a9e97f84cacd612b05"
KEY = "homotopyEndBreakingPreglue158e49"
DOC = "docs/validation/homotopy-end-breaking-preglue-158e"
EV = "blueprint/evidence/homotopy-end-breaking-preglue-158e"
ARCHIVE_PATH = DOC + "/hosted-48511475276/receiver-artifact.zip"
ARCHIVE_SHA256 = "8b86b5fcfc6b1574c5362f44e20b41289dba8c5e89d97dd67c581b34e543b9f9"
PRODUCER_ZIP_SHA256 = "848f0727405cac7cb1309d5f0a298968c45b83060e1dd8033a11bcfa52e054f1"
BEFORE_PATH = EV + "/before-promotion.json"
ACCEPTANCE_PATH = EV + "/acceptance.json"
REMOVED = ["continuation-analysis--parameter-fredholm", "continuation-analysis--parameter-universal-onto", "continuation-analysis--identity-face-regularity"]
REMOVED_IDS = {"edge-920f-d4dba0af18f23ad39364", "edge-920f-0c85e96630182e5ff38b", "edge-920f-6bc80ccaf59084114664"}
ADDED_IDS = {"edge-homotopy-158e49-0", "edge-homotopy-158e49-1"}
CLOSURE_PATH = DOC + "/import-closure-844de0b8.json.gz"
CLOSURE_SHA256 = "55f20205cf9fbd179b7d60ef4fdcd7f42f41bcd09aa306208fdbd62bc473a751"
CLOSURE_JSON_SHA256 = "cff1d26aaa417290db5a050455b281c5816cf2cce0c583698a00e6ade4562735"
KEPT = ["continuation-analysis--parameter-data", "cylindrical-test-curves--all-strip-regularity"]
OWNED = {
    "JainFirst/Unconditional/HomotopyEndBreakingPreglue/Generic.lean":
        "3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488",
    "JainFirst/Unconditional/HomotopyEndBreakingPreglue/Main.lean":
        "61f49983c0d77abe830d67731d0c430496b3be3db20f0cfefc737c1e2ec0238e",
    "JainFirst/Unconditional/HomotopyEndBreakingPreglue/Audit.lean":
        "08aa196b4773ca8446a79ef8f7597dfd25e0c5d4470835e62192039425d44909",
}
REVIEW_HASHES = {
    CLOSURE_PATH: CLOSURE_SHA256,
    DOC + "/post-stall-evidence-review.json":
        "fe804bf89e9938cd95e142ed1a203f238eeb5e8e26b1f3cb06cdd181caca5f17",
    DOC + "/post-stall-evidence-review.md":
        "584cd38d40073050ff11592c7d0c7ac7236ea996176d2760fbfcd684e5d7713b",
    DOC + "/source-import-closure-check.py":
        "d3aa123ede3962ce36ed0b78c62db1fecdd50701ff3816e7f93e8c08ea964307",
    DOC + "/current-main-contract-review.md":
        "10a885c5ff5b8fcf88a3b81dc55abf8b10fbfa7fd5b958e62e26794e20d67c89",
    DOC + "/current-main-import-header-completeness.json":
        "513a1e02db6fa594351eac7f3c46b5bf6000a8e84a045cba7587779716a6185b",
    ARCHIVE_PATH: ARCHIVE_SHA256,
    DOC + "/compiled-contract-review.md":
        "e8982f9c927305870d5e82efbaa7fab32859c27aab81e6b38850483f20257b37",
    DOC + "/independent-executed-contract-review.md":
        "68031654a6c007c629df424583f635c346a5a3b33c1949a24a5ed01d2c59c903",
    DOC + "/hosted-48511475276/report.json":
        "aaf6e04e0790c7a924046fb3421efe931f1a2ce7cf050c3138e9c31cac1a548e",
}
INPUT_PATHS = [
    "README.md",
    "blueprint/README.md",
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/atomic/decisions.json",
    "blueprint/frozen.json",
    "blueprint/frozen_layout.json",
    "blueprint/frozen.lock.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/build.py",
    "blueprint/template.html",
    "blueprint/archive_template.html",
    "blueprint/layout_areas.json", "blueprint/math-references.json",
    "blueprint/geometry.py", "blueprint/route_layout.py", "blueprint/arrow_geometry.py",
    "AGENTS.md", "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf",
]
JSON_FILES = [
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/atomic/decisions.json", "blueprint/frozen.json",
    "blueprint/frozen_layout.json", "blueprint/frozen.lock.json",
    "blueprint/evidence/complete-source-audit.json",
]

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def dump(data):
    return (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()

def digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    actual = {k: v for k, v in node.items() if k not in generated}
    return sha(json.dumps(actual, ensure_ascii=False, sort_keys=True).encode())

def counts(data):
    status = Counter(n["status"] for n in data["nodes"])
    assert set(status) <= {"proved", "open", "conditional"}
    return {"nodes": len(data["nodes"]),
            "edges": sum(len(n["needs"]) for n in data["nodes"]),
            "statuses": {k: status[k] for k in ("proved", "open", "conditional")}}

def groups(layout, cls):
    result = []
    def walk(item):
        if item["attributes"].get("class") == cls:
            result.append(item)
        for child in item["children"]:
            walk(child)
    walk(layout)
    return result

def edge_title(item):
    names = [c["text"] for c in item["children"] if c["tag"].endswith("}title")]
    assert len(names) == 1
    return names[0]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--baseline", required=True,
                        help="Immutable published integration commit; must equal HEAD.")
    parser.add_argument("--main-baseline", required=True,
                        help="Independently reviewed immutable main ancestor pinned by the candidate request.")
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    root = args.repo.resolve()
    baseline = args.baseline
    main_baseline = args.main_baseline
    assert re.fullmatch(r"[0-9a-f]{40}", baseline), "Require an immutable full baseline"
    assert main_baseline == MAIN_BASELINE, "Require the exact independently reviewed current main"
    assert sys.flags.optimize == 0, "Proof metadata guards must not run under Python optimization"
    git = lambda *a: subprocess.check_output(["git", "-C", str(root), *a], text=True).strip()
    assert git("rev-parse", "HEAD") == baseline, "Wrong integration baseline"
    assert git("rev-parse", main_baseline + "^{commit}") == main_baseline
    for ancestor in (main_baseline, ACCEPTED_CONTROL):
        subprocess.run(["git", "-C", str(root), "merge-base", "--is-ancestor",
                        ancestor, baseline], check=True)
    assert not git("diff", "--name-only", "--", *INPUT_PATHS), "Input metadata has local edits"
    assert sha((root / HELPER).read_bytes()) == HELPER_SHA256, "Scoped adapter bytes differ"
    spec = importlib.util.spec_from_file_location("_homotopy_scoped_geometry_158e49", root / HELPER)
    assert spec is not None and spec.loader is not None
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    main_input_git_blobs = {}
    for path in INPUT_PATHS:
        main_bytes = subprocess.check_output(["git", "-C", str(root), "show",
                                              main_baseline + ":" + path])
        assert (root / path).read_bytes() == main_bytes, "Changed pinned-main input: " + path
        main_input_git_blobs[path] = git_blob(main_bytes)
    for path, expected in {**OWNED, **REVIEW_HASHES}.items():
        assert sha((root / path).read_bytes()) == expected, path

    closure_raw = gzip.decompress((root / CLOSURE_PATH).read_bytes())
    assert sha(closure_raw) == CLOSURE_JSON_SHA256
    closure = json.loads(closure_raw)
    assert closure["schema"] == "homotopy-end-preglue-accepted-import-closure-158e49/v1"
    assert closure["status"] == "all-accepted-project-inputs-unchanged"
    assert closure["main"] == main_baseline
    assert closure["main_tree"] == git("rev-parse", main_baseline + "^{tree}")
    assert closure["accepted_producer"] == "60d24de987276d04274800fdbd1a5b0e8ecc96b7"
    assert closure["accepted_receiver"] == ACCEPTED_CONTROL
    assert closure["project_modules"] == len(closure["files"]) == 3036
    assert closure["external_leaf_imports"] == 1084
    assert not closure["changed_project_sources"] and not closure["missing_project_sources"]
    assert closure["roots"] == [p.removesuffix(".lean").replace("/", ".") for p in OWNED]
    for path, binding in closure["files"].items():
        assert binding["sha256"] == binding["expected_sha256"] == sha((root / path).read_bytes()), path
    for path, binding in closure["configuration_pins"].items():
        current = (root / path).read_bytes()
        assert sha(current) == binding["sha256"] and git_blob(current) == binding["git_blob"], path
    source_compatibility = {
        "path": CLOSURE_PATH, "sha256": CLOSURE_SHA256,
        "decompressedSha256": CLOSURE_JSON_SHA256,
        "projectModulesRechecked": 3036, "externalLeafImports": 1084,
        "configurationPins": closure["configuration_pins"],
        "boundary": closure["boundary"],
    }

    assert (root / ARCHIVE_PATH).stat().st_size == 9602996, "Wrong archived receiver size"
    with zipfile.ZipFile(root / ARCHIVE_PATH) as archive:
        embedded = archive.getinfo("original-artifact.zip")
        assert embedded.file_size == 9273610, "Wrong embedded producer size"
        assert sha(archive.read(embedded)) == PRODUCER_ZIP_SHA256, "Wrong embedded producer ZIP"

    report = json.loads((root / (DOC + "/hosted-48511475276/report.json")).read_text())
    assert report["status"] == "evidence-verified-contract-review-required"
    assert report["receiver_run_id"] == "48514895467"
    assert report["receiver_run_attempt"] == "1"
    assert report["receiver_commit"] == ACCEPTED_CONTROL
    assert report["proof_reference_commit"] == PROOF
    assert report["request"]["producer_run_id"] == 48511475276
    assert report["request"]["artifact_id"] == 16387877244
    assert report["fresh_checks"]["fresh_roots"] == 3
    assert report["fresh_checks"]["fresh_output_facets"] == 18

    originals = {p: (root / p).read_bytes() for p in JSON_FILES}
    data = {p: json.loads(b) for p, b in originals.items()}
    for path, raw in originals.items():
        assert dump(data[path]) == raw, "Unexpected JSON formatting: " + path
    milestone = data["blueprint/milestones.json"]
    catalogue = data["blueprint/atomic/catalogue.json"]
    decisions = data["blueprint/atomic/decisions.json"]
    frozen = data["blueprint/frozen.json"]
    layout = data["blueprint/frozen_layout.json"]
    lock = data["blueprint/frozen.lock.json"]
    audit = data["blueprint/evidence/complete-source-audit.json"]
    original_nodes = copy.deepcopy(milestone["nodes"])
    node = next(n for n in milestone["nodes"] if n["id"] == TARGET)
    original_node = copy.deepcopy(node)
    catalogue_node = next(n for n in catalogue["nodes"] if n["id"] == TARGET)
    assert catalogue_node == node
    assert node["status"] == "open"
    assert node["needs"] == REMOVED
    before_counts = counts(milestone)
    assert before_counts == {"nodes": 688, "edges": 1697, "statuses": {"proved": 605, "open": 79, "conditional": 4}}
    assert audit["activeNodeCount"] == before_counts["nodes"]
    assert audit["activeEdgeCount"] == before_counts["edges"]
    assert audit["statusCounts"] == before_counts["statuses"]
    assert lock["nodes"] == before_counts["nodes"] and lock["edges"] == before_counts["edges"]
    node_map = {n["id"]: n for n in milestone["nodes"]}
    assert len(node_map) == before_counts["nodes"]
    assert all(node_map[k]["status"] == "proved" for k in KEPT)
    other_consumers = {k: sum(n["id"] != TARGET and k in n["needs"]
                              for n in milestone["nodes"]) for k in REMOVED}
    assert all(other_consumers.values()), "A reviewed supplier must retain its other consumers"
    assert digest(node) == "84d9443deab43c2a4aa3168911edf0b8a81a9e6a5a9464ee57c62c3a5cf4940b"
    assert audit["activeContracts"][TARGET]["nodeSha256"] == digest(node)
    assert KEY not in audit
    edge_names = {x + "->" + TARGET for x in REMOVED}
    removed_edges = [copy.deepcopy(e) for e in groups(layout, "edge")
                     if edge_title(e) in edge_names]
    assert len(removed_edges) == 3
    assert {e["attributes"]["id"] for e in removed_edges} == REMOVED_IDS
    original_layout = copy.deepcopy(layout)
    original_frozen = copy.deepcopy(frozen)
    original_decision = copy.deepcopy(decisions["nodes"][TARGET])
    snapshot = {
        "schema": "homotopy-end-preglue-before-158e49/v1",
        "baseline": baseline,
        "latestMain": main_baseline, "mainInputGitBlobs": main_input_git_blobs,
        "action": TARGET, "node": original_node,
        "activeContract": copy.deepcopy(audit["activeContracts"][TARGET]),
        "decision": original_decision,
        "frozenNode": copy.deepcopy(next(n for n in frozen["nodes"] if n["id"] == TARGET)),
        "removedEdgeObjects": removed_edges, "lock": copy.deepcopy(lock),
        "graphCounts": counts(milestone),
        "metadataSha256": {p: sha(b) for p, b in originals.items()},
        "preservation": "The original action and three removed arrow objects remain preserved here. No node is retired.",
    }
    assert not (root / BEFORE_PATH).exists()
    assert not (root / ACCEPTANCE_PATH).exists()

    node["status"] = "proved"
    node["needs"] = KEPT[:]
    node["files"] = original_node["files"] + list(OWNED)
    node["evidence"] = (
        "Proved by paperHomotopyEndBreakingPreglues in "
        "JainFirst/Unconditional/HomotopyEndBreakingPreglue/Main.lean for the literal "
        "NativeRelativeContinuationMoving.translatedData, all proper stages, either comparison "
        "direction, every nonnegative fixed homotopy neck and every relative parameter. The same "
        "retained datum, original moving tracks, full chord paths and supplied native "
        "continuation/autonomous representatives give the complete original negative and "
        "positive BreakingPreglueAt certificates. The chart and exact tails are constructed. "
        "Only the autonomous component is translated; the central continuation map is unchanged. "
        "The generic construction proves a threshold at least 2*T+4 for each configuration, and "
        "every later R has the literal continuous compactified preglue, smoothness on the closed "
        "physical strip, both boundary conditions and the original equation off the splice. "
        "A common threshold for the supplied finite configuration carrier follows from the existing "
        "finite-bound and At.mono lemmas; no threshold over arbitrary infinite families is asserted. "
        "Three fresh warning-as-error roots passed in producer 48511475276/1 at source "
        "60d24de987276d04274800fdbd1a5b0e8ecc96b7 (proof "
        "03e2ca015909fe867d0acea53cc67f34e4ad63a7). Independent hosted receiver 48514895467/1 "
        "and complete actual-contract review accepted 76 originating declarations, all 21 "
        "required heads and only propext/Classical.choice/Quot.sound. Exact acceptance: "
        + ACCEPTANCE_PATH + "; complete hosted receipt: " + DOC
        + "/hosted-48511475276/report.json. The three unnecessary immediate analytic arrows "
        "from parameter Fredholmness, parameter universal surjectivity and identity-face "
        "regularity are replaced by the two already-Proved parameter-data and all-strip "
        "geometric-data inputs. All their other consumers remain."
    )
    catalogue_node.clear()
    catalogue_node.update(copy.deepcopy(node))
    decisions["nodes"][TARGET]["reason"] = (
        original_decision["reason"] + " Accepted on 10 Dec 2026 after three fresh owned-root "
        "checks, exhaustive standard-three-axiom audit, full original compiled-contract "
        "readback and independently hosted receipt verification. The original statement and "
        "assumptions are preserved. The constructor works for every relative parameter and "
        "supplied native matched pair; exact tails and native compactified continuity suffice, "
        "so this action's three analytic prerequisites are replaced by the original two "
        "still-active, Proved parameter-data/all-strip witness inputs. All other consumers "
        "and action records remain unchanged. "
        "Acceptance: " + ACCEPTANCE_PATH + "."
    )
    next(n for n in frozen["nodes"] if n["id"] == TARGET)["needs"] = KEPT[:]
    layout, routing = helper.replace_target_routes(root, layout, milestone,
        json.loads((root / "blueprint/layout_areas.json").read_text()))
    data["blueprint/frozen_layout.json"] = layout
    assert groups(layout, "node") == groups(original_layout, "node")
    assert helper.layout_without_edges(layout, ADDED_IDS) == helper.layout_without_edges(original_layout, REMOVED_IDS)
    assert frozen["groups"] == original_frozen["groups"]
    for before, after in zip(original_frozen["nodes"], frozen["nodes"]):
        assert before == after or before["id"] == TARGET
    lock["reason"] += (
        " Accepted homotopy end-breaking preglue: replace exactly three unnecessary incoming "
        "analytic prerequisites (parameter-fredholm, parameter-universal-onto, identity-face-regularity) "
        "by the original two still-active Proved parameter-data/all-strip geometric-data inputs. "
        "The original construction works for every relative parameter and supplied native matched "
        "pair. All other consumers, action records, frozen node/panel/area objects and surviving "
        "arrows remain unchanged. Only the two restored edges are routed with the unchanged shared "
        "production Router and atlas-quadratic path generator; full production geometry validation "
        "passes. No global freeze or relayout. Acceptance: " + ACCEPTANCE_PATH + "."
    )
    lock["edges"] = before_counts["edges"] - 1
    lock["files"]["frozen.json"] = sha(dump(frozen))
    lock["files"]["frozen_layout.json"] = sha(dump(layout))

    def source_check(path, name, hypotheses, role="proof"):
        lines = (root / path).read_text().splitlines()
        hits = [i + 1 for i, line in enumerate(lines)
                if re.match(r"^(?:noncomputable )?(?:def|theorem|structure) " + re.escape(name) + r"\b", line)]
        assert len(hits) == 1, (path, name, hits)
        return {"path": path, "declaration": name, "line": hits[0],
                "materialHypotheses": hypotheses, "role": role}

    generic = "JainFirst/Unconditional/HomotopyEndBreakingPreglue/Generic.lean"
    main_path = "JainFirst/Unconditional/HomotopyEndBreakingPreglue/Main.lean"
    checks = [
        source_check(generic, "exists_negativeBreakingPreglueAt_of_tail",
            "Any supplied native matched continuation/autonomous pair, its common-chord coordinates, "
            "T >= 0 and the negative exact tail. Constructs the complete original certificate beyond "
            "a threshold R0 >= 2*T+4; splice chart entry and smoothness are proved internally."),
        source_check(generic, "exists_positiveBreakingPreglueAt_of_tail",
            "The analogous original positive native pair and positive exact tail. The autonomous "
            "component is shifted by -R and the continuation component remains fixed."),
        source_check(main_path, "coordinates",
            "The original retainedData hQ W p s b, proper stage, supplied moving comparison and its "
            "proved initial collar. Constructs the common-chord chart from paperEnd and endpoint "
            "geometry; no chart, gluing length, component map or desired preglue is supplied."),
        source_check(main_path, "negativeExactTail",
            "Literal translatedData of the original opposite comparison families at their supplied "
            "parameters; T >= 0 and every c. Proves coefficient equality on Iic(-T) and the original "
            "compactified negative track identities."),
        source_check(main_path, "positiveExactTail",
            "The same literal retained family. Proves coefficient equality on Ici(T+1) and the "
            "original positive track identities returning to the same starting brane."),
        source_check(main_path, "PaperHomotopyEndBreakingPreglues",
            "The full original BreakingPreglues predicate for both ends, unchanged retained datum, "
            "literal translated coefficients and moving lower track, fixed upper brane and the same "
            "constructed starting-chord coordinates at both ends.", "statement"),
        source_check(main_path, "paperHomotopyEndBreakingPreglues",
            "The original finite graph, incidence enumeration, strict trace-radius bounds, end "
            "certificate, retained window/member and proper stage; supplied opposite comparison "
            "families and parameters; T >= 0 and every c. No preglue, strip-regularity, index or "
            "desired smoothness/boundary certificate is assumed. Specialization preserves every "
            "original chosen native representative, weight and relative parameter."),
    ]
    audit["activeContracts"][TARGET] = {
        "nodeSha256": digest(node),
        "reviewBasis": audit["activeContracts"][TARGET]["reviewBasis"] + [KEY],
        "sourceChecks": checks,
    }
    for path in sorted(set(node["files"]) | {c["path"] for c in checks}):
        current = sha((root / path).read_bytes())
        assert path not in audit["sourceSha256"] or audit["sourceSha256"][path] == current
        audit["sourceSha256"][path] = current
    after_counts = counts(milestone)
    expected_after = copy.deepcopy(before_counts)
    expected_after["edges"] -= 1
    expected_after["statuses"]["open"] -= 1
    expected_after["statuses"]["proved"] += 1
    assert after_counts == expected_after
    for before, after in zip(original_nodes, milestone["nodes"]):
        if before["id"] != TARGET:
            assert before == after
    assert node["statement"] == original_node["statement"]
    assert node["assumptions"] == original_node["assumptions"]
    assert set(node) == set(original_node)

    acceptance = {
        "schema": "homotopy-end-preglue-acceptance-158e49/v2",
        "action": TARGET, "status": "proved", "date": "2026-12-10",
        "integrationBaseline": baseline, "mainBaseline": main_baseline,
        "mainInputGitBlobs": main_input_git_blobs,
        "proofReference": PROOF, "producer": report["request"],
        "receiver": {"run": 48514895467, "attempt": 1, "source": ACCEPTED_CONTROL,
                     "artifact": 16390016158, "artifactBytes": 9602996,
                     "artifactSha256": "8b86b5fcfc6b1574c5362f44e20b41289dba8c5e89d97dd67c581b34e543b9f9"},
        "report": {"path": DOC + "/hosted-48511475276/report.json",
                   "sha256": REVIEW_HASHES[DOC + "/hosted-48511475276/report.json"]},
        "reviews": [{"path": p, "sha256": h} for p, h in REVIEW_HASHES.items()
                    if p.endswith(".md")],
        "originalNodeSha256": digest(original_node), "nodeSha256": digest(node),
        "before": {"path": BEFORE_PATH, "sha256": sha(dump(snapshot))},
        "ownedSourceSha256": OWNED,
        "freshRoots": report["fresh_checks"]["fresh_roots"],
        "freshOutputFacets": report["fresh_checks"]["fresh_output_facets"],
        "compiledAudit": report["exhaustive_audit"]["completion"],
        "acceptedScope": "The complete original two-ended geometric preglue for the literal retained "
            "round-trip homotopy, every proper stage, both directions, every relative parameter and "
            "every supplied native matched pair. Original physical formulas, full chord paths, "
            "boundary tracks and all At/AtLength clauses are preserved.",
        "thresholdScope": "Per configuration, the generic theorem gives R0 >= 2*T+4 and the original "
            "At certificate holds for every R >= R0. A common threshold on the original supplied "
            "finite carrier follows from ContinuationBreakingNonlinear.exists_le_of_finite and "
            "the two original BreakingPreglueAt.mono lemmas. No new named finite-family theorem "
            "or uniform threshold over all arbitrary native pairs is claimed.",
        "removedImmediatePrerequisites": REMOVED, "restoredProvedDataPrerequisites": KEPT,
        "removedFrozenEdges": sorted(REMOVED_IDS), "addedFrozenEdges": sorted(ADDED_IDS),
        "scopedRouting": routing, "preservedOtherConsumers": other_consumers,
        "currentSourceCompatibility": source_compatibility,
        "graphBefore": snapshot["graphCounts"], "graphAfter": after_counts,
        "remainingScope": "Regular relative-parameter selection, finite-configuration selection, "
            "uniform residual estimates, analytic correction, gluing coverage and chain-homotopy "
            "counts retain their original separate obligations. The overall conjecture remains open.",
        "verificationBoundary": "Hosted receiver boundary: " + report["acceptance_boundary"]
            + " The completed independent compiled-contract reviews recorded above supply the "
            "additional original-action interpretation for this promotion.",
        "dependencyCheckScope": report["fresh_checks"]["dependency_check_scope"],
        "noLeanOrCommonControllerChange": True, "manuscriptAmendmentRequired": False,
        "durableEvidence": {
            "receiverArchive": {"path": ARCHIVE_PATH, "bytes": 9602996,
                                "sha256": ARCHIVE_SHA256},
            "embeddedProducerArchive": {"member": "original-artifact.zip", "bytes": 9273610,
                                        "sha256": PRODUCER_ZIP_SHA256},
            "scope": "The complete provider-hashed receiver artifact is preserved in the repository. "
                "Its embedded complete original producer ZIP is byte-checked again by this promotion. "
                "The separately pinned hosted report and completed reviews retain the exact "
                "receipt and mathematical acceptance boundary.",
        },
    }
    audit["activeNodeCount"] = after_counts["nodes"]
    audit["activeEdgeCount"] = after_counts["edges"]
    audit["statusCounts"] = after_counts["statuses"]
    audit[KEY] = {
        "date": "2026-12-10", "actions": [TARGET], "addedActions": [], "retiredActions": [],
        "acceptance": {"path": ACCEPTANCE_PATH, "sha256": sha(dump(acceptance))},
        "proofReference": PROOF, "mainBaseline": main_baseline,
        "producerRun": "48511475276/1", "receiverRun": "48514895467/1",
        "originalNodeSha256": digest(original_node), "nodeSha256": digest(node),
        "arrowsRemoved": [{"from": x, "to": TARGET} for x in REMOVED],
        "arrowsAdded": [{"from": x, "to": TARGET} for x in KEPT],
        "graphBefore": snapshot["graphCounts"], "graphAfter": after_counts,
        "scope": acceptance["acceptedScope"],
        "verificationBoundary": acceptance["verificationBoundary"],
    }
    for path, raw in [(BEFORE_PATH, dump(snapshot)), (ACCEPTANCE_PATH, dump(acceptance))]:
        audit["reviewFiles"][str(Path(path).relative_to("blueprint"))] = sha(raw)
    for path, expected in REVIEW_HASHES.items():
        audit["reviewFiles"]["../" + path] = expected

    outputs = {p: dump(d) for p, d in data.items()}
    outputs[BEFORE_PATH] = dump(snapshot)
    outputs[ACCEPTANCE_PATH] = dump(acceptance)
    for path in ["README.md", "blueprint/README.md"]:
        original = (root / path).read_text()
        assert "<!-- BEGIN homotopy-end-breaking-preglue-158e -->" not in original
        pattern = r"The current active blueprint has \*\*\d+ actions and \d+ arrows: \d+ Formalized,\s+\d+ Open and \d+ Conditional\*\*"
        current_summary = (
            f"The current active blueprint has **{after_counts['nodes']} actions and {after_counts['edges']} arrows: "
            f"{after_counts['statuses']['proved']} Formalized, {after_counts['statuses']['open']} Open "
            f"and {after_counts['statuses']['conditional']} Conditional**"
        )
        updated, n = re.subn(pattern, current_summary, original, count=1)
        assert n == 1
        prefix = "../" if path.startswith("blueprint/") else ""
        eprefix = "evidence/" if path.startswith("blueprint/") else "blueprint/evidence/"
        note = (
            "<!-- BEGIN homotopy-end-breaking-preglue-158e -->\n"
            "The §3.1 end-breaking preglue is **Formalized** for the actual retained round-trip "
            "homotopy, both attaching ends and every proper stage. The construction keeps the "
            "central continuation map and selected data fixed, translates only the autonomous "
            "strip, and proves smoothness, both complete outer chord paths and both boundary "
            "conditions for every sufficiently large gluing neck. Thresholds are pointwise in "
            "the configuration; the supplied finite family has a common threshold by the existing "
            "finite-bound and monotonicity lemmas.\n\n"
            "Three fresh warning-as-error roots passed. The exhaustive audit covers 76 declarations "
            "(34 private), all 21 required public heads, complete types and definition bodies, "
            "using only the standard three axioms. The independently hosted receiver and full "
            "original-contract reviews passed. [Exact acceptance](" + eprefix
            + "homotopy-end-breaking-preglue-158e/acceptance.json) · [Compiled contract review]("
            + prefix + DOC + "/compiled-contract-review.md) · [Independent executed review]("
            + prefix + DOC + "/independent-executed-contract-review.md). The current-source review "
            "rechecks all 3,036 transitive project modules against the accepted producer. Three "
            "unnecessary analytic prerequisites are replaced by the two original, still-active "
            "Proved geometric-data inputs; all other action records and consumers remain. Regular "
            "parameter selection, error estimates, correction, gluing coverage and the final "
            "conjecture retain their separate obligations. No manuscript amendment is required.\n"
            "<!-- END homotopy-end-breaking-preglue-158e -->\n\n"
        )
        position = updated.find("<!-- BEGIN ")
        assert position >= 0
        outputs[path] = (updated[:position] + note + updated[position:]).encode()

    summary = {"baseline": baseline, "mainBaseline": main_baseline,
               "mainInputGitBlobs": main_input_git_blobs,
               "action": TARGET, "countsBefore": snapshot["graphCounts"],
               "countsAfter": after_counts, "removedEdges": sorted(edge_names),
               "addedEdges": [x + "->" + TARGET for x in KEPT],
               "files": {p: sha(b) for p, b in outputs.items()},
               "allOtherActionRecordsUnchanged": True,
               "allFrozenNodeObjectsUnchanged": True,
               "allSurvivingEdgeObjectsUnchanged": True}
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    if not args.apply:
        print("Prepared in memory only; no repository mutation.")
        return
    for path, raw in outputs.items():
        destination = root / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
    print("Applied metadata only. The actual blueprint builder and independent review remain required.")

if __name__ == "__main__":
    main()

