#!/usr/bin/env python3
"""Verify the real post-helper diff; write a report only after every check passes.

Run after the approved integration helper. All inputs, the helper and --report
must be outside --repo except for the checkout itself. This program reads Git
objects and files; it never runs a build, writes a repository file, or changes
Git objects, commits or refs. The publisher's later single review wrapper is
explicitly outside this checked helper output.
"""
import argparse
import collections
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys

sys.dont_write_bytecode = True

HEAD = "feae93170a4871b544e20b515c01dc85487b4464"
TREE = "898af96377dd797fc2b70fb601112d19ab7bfa7f"
PROOF = "c524d49de3d941a8c874ba062a84927b11e8fcb1"
HELPER_SHA = "72e2a9c881f8deb47596fa86c4225b67ee0c92214a39988bd754abb9f8498154"
ACCEPTED_PATHS_SHA = "c270c920db8972b8bd11db8bb65a4fe032c5f9bd78fbb8de5ef3e6d9b3977871"
ACCEPTED_CONTEXT_SHA = "3d482f02a7b58594058666e0a669a2beea7512346c6343843e9602adbe04a807"
ACCEPTED_BUILD_SHA = "52423d7771f4b7971bf45729545b2302a94b43d26cad72dd4e61fde409ed3cfc"
ACTUAL_SHA = "be48240431d2f43732c23279c4371350f8191c6ead60a04bbb355f65c69a9786"
BASE_REVIEW_SHA = "ccb78b2126353df67fb90c2efcf498e7097ca651fb5246491ed992e5cd300ef9"
PRODUCER = 47757818714
REVIEW_RUN = "47761865036"
ACTION = "continuation-analysis--universal-onto"
FREDHOLM = "continuation-analysis--fredholm"
PREFIX = "blueprint/evidence/native-continuation-universal"
BUILD = PREFIX + "-build.json"
CONTRACT = PREFIX + "-contract-review.json"
REFEREE = PREFIX + "-referee.md"
INTEGRATION = PREFIX + "-integration.json"
BUILD_LOG = PREFIX + "/blueprint-build.log"
HISTORY = "blueprint/atomic/history/native-continuation-universal-before.json"
PUBLICATION_REVIEW = PREFIX + "-publication-review.json"
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
AUDIT = "blueprint/evidence/complete-source-audit.json"
REFERENCES = "blueprint/math-references.json"
MANIFEST = "blueprint/atomic/manifest.json"
COORDINATION = "blueprint/coordination.md"
MOD = "JainFirst.Pairwise.NativeSelectedContinuationUniversal"
TARGETS = {MOD + s for s in ("", "Tests", "Geometry", "Parameters", "Directions",
                           "Targets", "Readout", "Actual", "Audit")}
TARGET_FILES = {m.replace(".", "/") + ".lean" for m in TARGETS}
ACTION_FILES = sorted(TARGET_FILES) + [
    "JainFirst/Pairwise/HamiltonianImageContinuationUniversal.lean"]
CONFIGS = {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}
FROZEN = {"blueprint/" + p for p in
          ("frozen.json", "frozen_layout.json", "layout_areas.json", "frozen.lock.json")}
SUMMARIES = {"README.md", "blueprint/README.md", "leftover_plan.md"}
METADATA = SUMMARIES | {COORDINATION, MILESTONES, REFERENCES, CATALOGUE, MANIFEST,
                       AUDIT, CONTRACT, REFEREE, HISTORY, INTEGRATION, BUILD_LOG}
RENDERED = {"blueprint/index.html", "blueprint/dependency_graph.svg"}
BEFORE = {"proved": 527, "open": 76, "conditional": 5}
AFTER = {"proved": 528, "open": 75, "conditional": 5}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SELECTED_HEADS = {
    "surjective_nativeContinuation_fderiv",
    "surjective_fixedSphereProduct_nativeContinuation_fderiv",
    "surjective_selected_nativeContinuation_fderiv",
    "nativeContinuationState_interiorTest", "framedResidual_hasFDerivAt",
    "nativeParameter_readout", "exists_HamiltonianDirection_mem_closure_range",
    "contDiffOn_continuationCoefficients", "continuousOn_frame_zero_complex",
    "nativeState_readout_of_coefficients", "nativeParameter_readout_of_coefficients",
    "FixedPairUniversalWitness", "fixedPairUniversalWitness_of_fredholm",
    "exists_retainedOrdinaryFixedPairUniversal",
    "exists_baseline_nativeContinuation_universal",
    "selected_nativeContinuation_universal_of_originalPacketWeight",
}
EXPECTED_ACTION = {
    "id": ACTION, "title": "Realize the permitted continuation variations",
    "statement": "The full state-plus-admissible-perturbation derivative of the retained continuation section is surjective at every required zero.",
    "needs": ["continuation-analysis--sections", FREDHOLM, "continuation-data"],
    "witnesses": {
        "continuationData": "continuation-data",
        "continuationWeight": "continuation-analysis--common-weight",
        "continuationSection": "continuation-analysis--sections",
    },
}
EXPECTED_EVIDENCE = (
    "The original native continuation derivative is universally onto at the retained zero centre "
    "for every actual native pair (a0,u). The eight implementation sources prove the actual weighted "
    "interior tests, intrinsic coefficient regularity and square identity, continuity of the same "
    "frame, literal Hilbert-parameter derivative, and common-support approximation in the closure "
    "of the actual B range. Concrete consumers retain compact sphere products and both baseline/"
    "selected moving comparisons with the original K.family, full chords, tracks, positive weight "
    "and tangent planes. Readout derives the two physical block formulas from the retained "
    "coefficient record. For compact pairs, Actual consumes one proved Fredholm witness and retains "
    "all its facts. For moving comparisons, it selects one original geometric tuple and applies "
    "actualMovingRetainedChart_isFredholm to that same tuple; the result retains original nonlinear "
    "boundary membership, both tangent-plane pullbacks, full ends and section smoothness. The same "
    "section, L and B remain throughout; derivative uniqueness identifies the existing parameter "
    "block. Its concrete conclusions have no additional Fredholm, test, regularity or target-"
    "surjectivity premise. This action does not supply regular-member selection, geometric index, "
    "compactification or gluing. "
    "Exact nine-root strict acceptance and exhaustive eight-origin/42-public-head standard-axiom "
    "audit: blueprint/evidence/native-continuation-universal-build.json. Independent full-contract "
    "and paper review: native-continuation-universal-contract-review.json and "
    "native-continuation-universal-referee.md."
)
EXPECTED_REFERENCE = (
    "The exact original-section application is checked in native-continuation-universal-build.json "
    "and its independent contract/referee reviews. The compact upgrade retains one proved Fredholm "
    "witness. Each moving upgrade selects one original geometric tuple and applies the proved "
    "Fredholm theorem to that same tuple, retaining original boundary membership and both tangent-"
    "plane pullbacks with the unchanged section and state/parameter blocks. Actual tests, frame/"
    "coefficients, permitted parameter derivative and supported-direction approximation are "
    "derived for the retained family; the recovered physical readouts identify those same blocks."
)
EXPECTED_COORDINATION = (
    "Completed Codex continuation universal-surjectivity lane (6 Dec, session 215c, PR #40): "
    "exactly continuation-analysis--universal-onto moves Open to Formalized after nine fresh "
    "strict roots, an exhaustive eight-origin/42-public-head standard-axiom audit and independent "
    "full-contract/manuscript/evidence review. The literal original derivative is onto at every "
    "actual native solution centre. Compact upgrades retain one proved Fredholm witness; moving "
    "upgrades select one original geometric tuple and apply the proved Fredholm theorem to that "
    "same tuple, retaining original boundary membership and both tangent-plane pullbacks. Compact "
    "and both baseline/selected moving comparisons retain the original family, full chords, weight, "
    "planes, tube and parameter. Quadradot's completed continuation-analysis--fredholm and "
    "continuation-analysis--native-local-zeros records are preserved. No other ordinary/trine, "
    "coherent correction, collar, compactification, vertex/base-matrix, weight, regular selection "
    "or homotopy action is claimed. The owned universal-onto claim is released. See blueprint/evidence/"
    "native-continuation-universal-build.json and native-continuation-universal-integration.json. "
    "All concurrent claims and frozen graph positions are preserved."
)

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode()

def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def decode(raw):
    def bad_constant(value):
        raise RuntimeError("Non-finite JSON constant: " + value)
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=bad_constant)

def relative(value):
    require(isinstance(value, str) and value and "\\" not in value and "\0" not in value,
            "Invalid path")
    p = PurePosixPath(value)
    require(not p.is_absolute() and p.as_posix() == value
            and all(x not in ("", ".", "..") for x in value.split("/")), "Escaping path")
    return value

def checked_path(root, value):
    relative(value)
    p = root / value
    require(p.resolve().is_relative_to(root), "Path escapes root: " + value)
    for q in (p, *p.parents):
        if q == root:
            break
        require(not q.is_symlink(), "Symlink: " + value)
    return p

def without(mapping, keys):
    return {k: v for k, v in mapping.items() if k not in keys}

def inventory(root, skip_git=False):
    result = {}
    for directory, dirs, files in os.walk(root):
        here = Path(directory)
        if skip_git and here == root:
            dirs[:] = [x for x in dirs if x != ".git"]
            files = [x for x in files if x != ".git"]
        for name in dirs:
            require(not (here / name).is_symlink(), "Directory symlink in checked tree")
        for name in files:
            p = here / name
            rel = p.relative_to(root).as_posix()
            relative(rel)
            st = p.stat(follow_symlinks=False)
            require(stat.S_ISREG(st.st_mode), "Non-regular file: " + rel)
            h256, hgit = hashlib.sha256(), hashlib.sha1()
            hgit.update(b"blob " + str(st.st_size).encode() + b"\0")
            length = 0
            with p.open("rb") as f:
                for chunk in iter(lambda: f.read(1024 * 1024), b""):
                    length += len(chunk)
                    h256.update(chunk)
                    hgit.update(chunk)
            end = p.stat(follow_symlinks=False)
            require((length, st.st_size, st.st_mtime_ns) ==
                    (end.st_size, end.st_size, end.st_mtime_ns), "File changed while reading: " + rel)
            result[rel] = {"sha256": h256.hexdigest(), "git_blob": hgit.hexdigest(),
                           "mode": "100755" if st.st_mode & stat.S_IXUSR else "100644"}
    return result

def main(args):
    repo, output, accepted = (p.resolve() for p in
                              (args.repo, args.integration_output, args.accepted_evidence))
    helper, report_path = args.helper.resolve(), args.report.resolve()
    require(repo.is_dir() and output.is_dir() and accepted.is_dir(), "Missing input directory")
    require(not report_path.exists(), "Refusing to overwrite an existing report")
    for p in (output, accepted, helper, report_path):
        require(not p.is_relative_to(repo), "Input/helper/report must be outside checkout")
    require(output != accepted and not output.is_relative_to(accepted)
            and not accepted.is_relative_to(output), "Output and evidence must be separate")
    require(not report_path.is_relative_to(output) and not report_path.is_relative_to(accepted),
            "Report must be outside helper/evidence output")
    require(sha(helper.read_bytes()) == HELPER_SHA, "Unapproved helper bytes")

    def git(*words):
        done = subprocess.run(["git", "-C", str(repo), *words], check=True,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        return done.stdout

    require(git("rev-parse", "HEAD").decode().strip() == HEAD, "Wrong checkout HEAD")
    require(git("rev-parse", HEAD + "^{tree}").decode().strip() == TREE, "Wrong baseline tree")
    git("merge-base", "--is-ancestor", PROOF, HEAD)
    oldtree = {}
    for entry in git("ls-tree", "-r", "-z", HEAD).split(b"\0"):
        if not entry:
            continue
        attrs, path = entry.split(b"\t", 1)
        mode, kind, oid = attrs.decode().split()
        name = relative(path.decode())
        require(kind == "blob" and mode in ("100644", "100755"), "Unsupported baseline entry")
        require(name not in oldtree, "Duplicate baseline path")
        oldtree[name] = {"mode": mode, "git_blob": oid}
    oldcache = {}
    def old_bytes(path):
        require(path in oldtree, "Missing baseline file: " + path)
        if path not in oldcache:
            oldcache[path] = git("show", HEAD + ":" + path)
        return oldcache[path]
    def before(path):
        return decode(old_bytes(path))
    def raw(path):
        return checked_path(repo, path).read_bytes()
    def current(path):
        return decode(raw(path))

    actual = inventory(repo, skip_git=True)
    require(set(oldtree) <= set(actual), "A baseline file was deleted")
    for path, entry in oldtree.items():
        require(actual[path]["mode"] == entry["mode"], "Tracked executable mode changed: " + path)
    changed = {p for p in set(oldtree) | set(actual)
               if p not in oldtree or actual[p]["git_blob"] != oldtree[p]["git_blob"]}
    require(PUBLICATION_REVIEW not in actual, "Publication wrapper must be added only later")
    require(all(p in actual for p in changed), "Deleted changed file")

    ap_raw = (accepted / "paths.json").read_bytes()
    ac_raw = (accepted / "context.json").read_bytes()
    require(sha(ap_raw) == ACCEPTED_PATHS_SHA and sha(ac_raw) == ACCEPTED_CONTEXT_SHA,
            "Accepted payload/context manifest pin mismatch")
    evidence_paths = decode(ap_raw)
    require(isinstance(evidence_paths, list) and evidence_paths == sorted(set(evidence_paths))
            and len(evidence_paths) == 25, "Wrong accepted evidence inventory")
    for p in evidence_paths:
        relative(p)
        require(p.startswith("blueprint/evidence/"), "Evidence outside its namespace")
        require(raw(p) == checked_path(accepted, p).read_bytes(), "Accepted evidence changed: " + p)
    require(changed <= METADATA | RENDERED | set(evidence_paths), "Unrelated path changed")
    require(all(actual[p]["mode"] == "100644" for p in changed), "Unexpected published file mode")

    exported = decode((output / "paths.json").read_bytes())
    require(isinstance(exported, list) and exported == sorted(changed | set(evidence_paths)),
            "Helper export inventory differs from actual complete diff")
    exported_files = inventory(output)
    require(set(exported_files) == set(exported) | {"paths.json", "context.json"},
            "Extra or missing helper output")
    for p in exported:
        require(checked_path(output, p).read_bytes() == raw(p), "Export/worktree mismatch: " + p)

    build = current(BUILD)
    require(actual[BUILD]["sha256"] == ACCEPTED_BUILD_SHA, "Immutable accepted build report differs")
    require(build["schema"] == "native-continuation-universal-independent-hosted-build/v2",
            "Wrong accepted build schema")
    require(build["status"] == "independently-reviewed-nine-root-strict-success"
            and build["proof_source_commit"] == PROOF
            and build["provider"]["run_id"] == PRODUCER
            and build["independent_review"]["run_id"] == REVIEW_RUN, "Accepted build identity differs")
    actx = decode(ac_raw)
    require(actx["status"] == build["status"] and actx["proof_source_commit"] == PROOF
            and actx["producer_run_id"] == PRODUCER and actx["review_run_id"] == REVIEW_RUN
            and actx["reviewer_head"] == build["independent_review"]["reviewer_head"],
            "Accepted context is not bound to the build")
    durable_path = build["full_evidence"]["durable_repository_manifest"]
    require(durable_path == PREFIX + "/manifest.json"
            and actual[durable_path]["sha256"] == build["full_evidence"]["durable_manifest_sha256"],
            "Durable evidence manifest binding differs")
    durable = current(durable_path)
    require(durable["schema"] == "continuation-universal-durable-evidence/v1"
            and durable["proof_source_commit"] == PROOF
            and set(evidence_paths) == set(durable["files"]) | {durable_path, BUILD},
            "Durable evidence inventory differs")
    for p, row in durable["files"].items():
        require(actual[p]["sha256"] == row["sha256"] and len(raw(p)) == row["bytes"],
                "Durable evidence payload pin differs: " + p)
    config = {p: actual[p]["sha256"] for p in sorted(CONFIGS)}
    require(build["configuration_files"] == config, "Accepted/current configurations differ")
    targets = build["targets"]
    require(len(targets) == 9 and {x["module"] for x in targets} == TARGETS
            and {x["source"] for x in targets} == TARGET_FILES, "Wrong strict-root inventory")
    for row in targets:
        require(row["source"] == row["module"].replace(".", "/") + ".lean"
                and row["source_sha256"] == actual[row["source"]]["sha256"]
                and row["strict"] is True and row["exit_code"] == 0
                and row["inputs_unchanged"] is True and len(row["six_part_artifacts"]) == 6,
                "Strict-root current-source binding differs")
        for key, digest_key in (("receipt_repository_path", "receipt_sha256"),
                                ("log_repository_path", "log_sha256")):
            require(actual[row[key]]["sha256"] == row[digest_key], "Root receipt/log binding differs")
    accepted_audit = build["axiom_audit"]
    summary = accepted_audit["summary"]
    require(summary == {"declarations": 241, "private": 128, "required_public": 42,
                        "origins": 8, "distinct_axioms": sorted(STANDARD_AXIOMS)},
            "Wrong accepted current audit totals")
    require({r["module"] for r in accepted_audit["origins"]} == TARGETS - {MOD + "Audit"}
            and len(accepted_audit["origins"]) == 8, "Wrong accepted origins")
    declared_kinds = collections.Counter(k for heads in accepted_audit["required_heads"].values()
                                         for k in heads.values())
    require(dict(declared_kinds) == {"theorem": 34, "definition": 8}, "Wrong public head kinds")

    bms, ms = before(MILESTONES), current(MILESTONES)
    bcat, cat = before(CATALOGUE), current(CATALOGUE)
    def nodes(doc):
        rows = doc["nodes"]
        result = {n["id"]: n for n in rows}
        require(len(result) == len(rows), "Duplicate action")
        return result
    bn, nn, bc, nc = nodes(bms), nodes(ms), nodes(bcat), nodes(cat)
    require(len(bn) == len(nn) == 608 and len(bc) == len(nc) == 1110, "Action inventory changed")
    require([n["id"] for n in bms["nodes"]] == [n["id"] for n in ms["nodes"]]
            and [n["id"] for n in bcat["nodes"]] == [n["id"] for n in cat["nodes"]],
            "Action identities/order changed")
    require(without(bn, {ACTION}) == without(nn, {ACTION})
            and without(bc, {ACTION}) == without(nc, {ACTION}), "A peer action changed")
    require(without(bms, {"nodes"}) == without(ms, {"nodes"}), "Graph metadata changed")
    require(dict(collections.Counter(n["status"] for n in bn.values())) == BEFORE
            and dict(collections.Counter(n["status"] for n in nn.values())) == AFTER,
            "Wrong status transition")
    require(sum(len(n["needs"]) for n in nn.values()) ==
            sum(len(n["needs"]) for n in bn.values()) == 1408, "Arrows changed")
    old_action, action = bn[ACTION], nn[ACTION]
    require({k: old_action[k] for k in EXPECTED_ACTION} == EXPECTED_ACTION, "Original action changed")
    require(old_action["status"] == "open" and action["status"] == "proved"
            and "conditionalOn" not in action, "Owned action not unconditionally promoted")
    require(without(action, {"status", "conditionalOn", "files", "evidence"}) ==
            without(old_action, {"status", "conditionalOn", "files", "evidence"}),
            "Original statement/inputs/witnesses or other action fields changed")
    require(action == nc[ACTION] and old_action == bc[ACTION], "Catalogue action differs")
    require(action["files"] == ACTION_FILES and action["evidence"] == EXPECTED_EVIDENCE,
            "Wrong actual scope/source files or same-chart boundary narrative")

    ba, au = before(AUDIT), current(AUDIT)
    br, refs = before(REFERENCES), current(REFERENCES)
    require(len(ba["activeContracts"]) == len(au["activeContracts"]) == 608
            and without(ba["activeContracts"], {ACTION}) ==
            without(au["activeContracts"], {ACTION}), "A peer source contract changed")
    require(len(br["nodes"]) == len(refs["nodes"]) == 608
            and without(br["nodes"], {ACTION}) == without(refs["nodes"], {ACTION})
            and without(br, {"nodes"}) == without(refs, {"nodes"}), "A peer reference changed")
    expected_ref = copy.deepcopy(br["nodes"][ACTION])
    expected_ref["note"] = EXPECTED_REFERENCE
    require(refs["nodes"][ACTION] == expected_ref, "Owned reference changed beyond exact retained-chart note")
    old_evidence = bcat.get("sourceEvidence", {})
    require("nativeContinuationUniversal" not in old_evidence
            and without(cat["sourceEvidence"], {"nativeContinuationUniversal"}) == old_evidence
            and without(cat, {"nodes", "sourceEvidence"}) ==
            without(bcat, {"nodes", "sourceEvidence"}), "Peer source evidence changed")
    source_packet = cat["sourceEvidence"]["nativeContinuationUniversal"]
    require(source_packet["current"] is True
            and source_packet["evidence"] == "evidence/native-continuation-universal-build.json",
            "Wrong source-evidence attachment")
    require(len(source_packet["records"]) == 9
            and {r["path"] for r in source_packet["records"]} == TARGET_FILES,
            "Wrong source-evidence records")
    for row in source_packet["records"]:
        require(row["sourceSha256"] == actual[row["path"]]["sha256"]
                and row["activeSupport"] == ([] if row["path"].endswith("Audit.lean") else [ACTION]),
                "Source-evidence record binding differs")

    old_review, review = before(CONTRACT), current(CONTRACT)
    require(sha(old_bytes(CONTRACT)) == BASE_REVIEW_SHA, "Wrong reviewed integration baseline")
    require(review["sourceSha256"] == old_review["sourceSha256"]
            and len(review["sourceSha256"]) == 36, "Reviewed source pins changed")
    for p, digest in review["sourceSha256"].items():
        require(actual[p]["sha256"] == digest, "Current reviewed source differs: " + p)
    require(actual[MOD.replace(".", "/") + "Actual.lean"]["sha256"] == ACTUAL_SHA,
            "Wrong boundary-strengthened Actual")
    require(review["policySha256"] == {p: actual[p]["sha256"] for p in old_review["policySha256"]}
            and len(review["policySha256"]) == 3, "Current policy pins differ")
    require(review["publicApiReview"] == old_review["publicApiReview"]
            and len(review["publicApiReview"]) == 42
            and review["sourceDeclaredPublicApiCount"] == 42
            and review["sourceDeclaredPublicApiKinds"] == {"theorems": 34, "definitions": 8},
            "Public API changed")
    expected_checks = [
        {"path": row["path"], "declaration": row["declaration"], "line": row["line"],
         "sourceSha256": actual[row["path"]]["sha256"], "materialHypotheses": row["contractReview"]}
        for row in old_review["publicApiReview"]
        if row["declaration"].split(".")[-1] in SELECTED_HEADS]
    require(len(expected_checks) == 16, "Wrong baseline 16-head attachment")
    sys.path.insert(0, str(repo / "blueprint"))
    spec = importlib.util.spec_from_file_location("independent_blueprint_digest", repo / "blueprint/build.py")
    builder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(builder)
    require(au["activeContracts"][ACTION] == {
        "nodeSha256": builder.reviewed_action_digest(action),
        "reviewBasis": ["nativeContinuationUniversal", CONTRACT, REFEREE],
        "sourceChecks": expected_checks}, "Actual 16-check action attachment differs")
    expected_pins = dict(ba["sourceSha256"])
    expected_pins.update({p: actual[p]["sha256"] for p in ACTION_FILES})
    require(au["sourceSha256"] == expected_pins and au["statusCounts"] == AFTER,
            "Source-audit pins/counts differ")
    require(without(au, {"activeContracts", "sourceSha256", "statusCounts", "nativeContinuationUniversal"})
            == without(ba, {"activeContracts", "sourceSha256", "statusCounts", "nativeContinuationUniversal"}),
            "Unrelated source-audit metadata changed")

    paragraphs = old_bytes(COORDINATION).decode().split("\n\n")
    owned = [i for i, p in enumerate(paragraphs)
             if p.startswith("Active Codex continuation universal-surjectivity lane")]
    require(len(owned) == 1, "Ambiguous baseline coordination claim")
    old_paragraph = paragraphs[owned[0]]
    paragraphs[owned[0]] = EXPECTED_COORDINATION
    require(raw(COORDINATION).decode() == "\n\n".join(paragraphs), "A peer paragraph/order changed")
    for p in SUMMARIES:
        previous = old_bytes(p)
        needle = b"527 Formalized, 76 Open and 5 Conditional"
        require(previous.count(needle) == 1 and raw(p) ==
                previous.replace(needle, b"528 Formalized, 75 Open and 5 Conditional", 1),
                "Non-count README change: " + p)

    require(HISTORY not in oldtree and INTEGRATION not in oldtree, "Integration already existed")
    history, integration = current(HISTORY), current(INTEGRATION)
    history_expected = {
        "integrationHead": HEAD, "proofSourceCommit": PROOF,
        "action": old_action, "catalogueAction": bc[ACTION],
        "sourceReview": ba["activeContracts"][ACTION], "mathReference": br["nodes"][ACTION],
        "statusCounts": BEFORE, "manifestCounts": before(MANIFEST)["counts"],
        "coordinationParagraph": old_paragraph, "proofContractReview": old_review,
        "referee": old_bytes(REFEREE).decode(),
        "previousMetadataSha256": {p: sha(old_bytes(p)) for p in sorted(METADATA & set(oldtree))},
    }
    require(all(history[k] == v for k, v in history_expected.items()), "Preserved before-record differs")
    bm, manifest = before(MANIFEST), current(MANIFEST)
    require(manifest["counts"] == bm["counts"], "Structural catalogue/archival counts changed")
    expected_preserved = dict(bm["preserved"])
    expected_preserved[HISTORY.removeprefix("blueprint/")] = sha(raw(HISTORY))
    require(manifest["preserved"] == expected_preserved
            and without(manifest, {"counts", "preserved", "nativeContinuationUniversal"}) ==
            without(bm, {"counts", "preserved", "nativeContinuationUniversal"}),
            "Unrelated manifest/history preservation changed")
    common = au["nativeContinuationUniversal"]
    require(common == manifest["nativeContinuationUniversal"]
            and all(integration[k] == v for k, v in common.items()),
            "Integration metadata disagrees")
    require(integration["schema"] == "native-continuation-universal-guarded-integration/v2"
            and integration["status"] == "accepted-blueprint-integration-candidate"
            and integration["integrationHead"] == HEAD and integration["proofSourceCommit"] == PROOF
            and integration["actions"] == [ACTION]
            and integration["statusChanges"] == {ACTION: "open -> proved"}
            and integration["statusCountsBefore"] == BEFORE
            and integration["statusCountsAfter"] == AFTER
            and integration["addedActions"] == integration["retiredActions"] == []
            and integration["arrowsAdded"] == integration["arrowsRemoved"] == 0,
            "Wrong actual integration scope")
    require(integration["unchangedOtherActiveActions"] == 607
            and integration["unchangedOtherCatalogueActions"] == 1109
            and integration["allLeanSourcesUnchanged"] is True
            and integration["originAudit"] == summary
            and integration["allCompiledProjectSourcesMatchIntegration"] == 2980
            and integration["rootConfigurationSha256"] == config, "Wrong integration evidence totals")
    require(integration["builder"]["exit_code"] == 0
            and len(integration["builder"]["command"]) == 2
            and integration["builder"]["command"][1] == "blueprint/build.py"
            and integration["builder"]["log"] == BUILD_LOG
            and integration["builder"]["log_sha256"] == actual[BUILD_LOG]["sha256"]
            and b"Built the single frozen blueprint:" in raw(BUILD_LOG), "Actual builder log binding failed")
    expected_changes = {p: {"before_sha256": sha(old_bytes(p)) if p in oldtree else None,
                            "sha256": actual[p]["sha256"]} for p in sorted(changed - {INTEGRATION})}
    require(integration["changedFilesBeforeThisReport"] == expected_changes,
            "Guarded integration report does not describe actual changed bytes")

    acceptance = review["finalAcceptance"]
    require("finalAcceptance" not in old_review
            and acceptance["status"] == "independently-accepted-exact-nine-root-build"
            and acceptance["proofSourceCommit"] == PROOF and acceptance["integrationHead"] == HEAD
            and acceptance["buildReport"] == BUILD and acceptance["buildReportSha256"] == actual[BUILD]["sha256"]
            and acceptance["strictRoots"] == 9 and acceptance["originAudit"] == summary
            and acceptance["projectClosureSourcesMatched"] == 2980
            and acceptance["rootConfigurationSha256"] == config
            and acceptance["sameStateFredholmStatus"] == "proved"
            and acceptance["blueprintDisposition"] == "proved"
            and acceptance["conditionalOn"] == []
            and acceptance["dischargedGeometricInputs"] == common["dischargedGeometricInputs"],
            "Current final acceptance is not bound to accepted evidence and actual integration")
    discharged = acceptance["dischargedGeometricInputs"]
    require(discharged == old_review["verdict"]["dischargedGeometricInputs"]
            and len(discharged) == 1, "Discharged geometric inputs changed")
    d = discharged[0]
    require(d["node"] == FREDHOLM and d["status"] == nn[FREDHOLM]["status"] == "proved"
            and d["statement"] == nn[FREDHOLM]["statement"]
            and d["witnesses"] == EXPECTED_ACTION["witnesses"]
            and d["nodeSha256"] == builder.reviewed_action_digest(nn[FREDHOLM])
            and d["evidencePath"] == "blueprint/evidence/native-continuation-fredholm.json"
            and d["evidenceSha256"] == actual[d["evidencePath"]]["sha256"]
            and d["publicationCommit"] == "ae0d13e1ac292796e55c08a8de2a16f7009a35e2",
            "Same-state Fredholm predecessor attachment changed")
    for phrase in ("same S/C/L", "withGeometry", "actualMovingRetainedChart_isFredholm"):
        require(phrase in d["attachment"], "Missing rich same-chart Fredholm attachment")
    expected_status = copy.deepcopy(old_review["verificationStatus"])
    expected_status.update({
        "strictBuild": "PASS: all nine exact current roots passed fresh warnings-as-errors compiler invocations; "
            "their receipts, six artifact parts and unchanged inputs were independently checked. See " + BUILD,
        "compiledExhaustiveAudit": "PASS: exact eight-origin/42-required-public-head audit, with recursive axioms restricted to "
            "propext, Classical.choice and Quot.sound; see the independent build report.",
        "metadataChangedByThisReview": False, "separateBlueprintIntegration": INTEGRATION,
        "policyPins": "PASS: all three reviewed policy files matched before integration. Their pins were refreshed "
            "after the exact count-only README edit; the prior review and policy hashes are preserved in "
            "blueprint/atomic/history/native-continuation-universal-before.json. Policy wording is unchanged.",
    })
    require(review["verificationStatus"] == expected_status, "Current verification narrative differs")
    expected_component_status = {
        ("independentReviewOfAuthoredComponents", "verdict"):
            "PASS source-level independent mathematical review; the exact current sources also passed "
            "the separate nine-root strict build and exhaustive audit recorded in " + BUILD,
        ("auditSourceReview", "status"):
            "PASS: the independently source-reviewed audit program also passed its exact strict execution; "
            "the separate build report records every originating declaration and required export.",
        ("predecessorAttachmentReview", "verdict"):
            "PASS: the independent same-tuple attachment and original-action contract review is now "
            "supported by the exact nine-root strict build and exhaustive audit in " + BUILD
            + "; all compiled project sources and the exact proved Fredholm predecessor match this "
            "integration checkout. The previous pending source-review record is preserved in " + HISTORY,
    }
    restored_review = copy.deepcopy(review)
    restored_review.pop("finalAcceptance")
    restored_review["policySha256"] = old_review["policySha256"]
    restored_review["verificationStatus"] = old_review["verificationStatus"]
    for (group, field), value in expected_component_status.items():
        require(review[group][field] == value, "Current component acceptance narrative differs")
        restored_review[group][field] = old_review[group][field]
    expected_zero_scope = copy.deepcopy(old_review["zeroCentreScopeReview"])
    regular = [r for r in expected_zero_scope["basis"] if r["action"] == "continuation-regularity"]
    require(len(regular) == 1, "Ambiguous separate regular-selection action")
    regular[0]["relationship"] = (
        "Consumes both universal-onto and native-local-zeros. The zero-chart identification was "
        "proved separately upstream; selecting one regular continuation member remains its own action.")
    require(review["zeroCentreScopeReview"] == expected_zero_scope, "Separate regular-selection scope differs")
    restored_review["zeroCentreScopeReview"] = old_review["zeroCentreScopeReview"]
    require(restored_review == old_review, "Historical/math/API contract fields changed")

    old_ref, new_ref = old_bytes(REFEREE).decode(), raw(REFEREE).decode()
    start, anchor = "## Review status\n\n", "The " + chr(96) + "paper_frontier" + chr(96)
    end_marker = "## Acceptance evidence to complete before publication"
    require(old_ref.count(start) == old_ref.count(anchor) == old_ref.count(end_marker) == 1,
            "Baseline referee anchors differ")
    new_status = (
        "## Review status\n\n"
        "The source-level mathematical and original-section contract review passes. The exact nine-root "
        "strict build and exhaustive actual-origin audit have now passed independent artifact/receipt "
        "review; the accepted sources also match every project dependency and root configuration in "
        "this integration checkout. The compact endpoints retain one proved Fredholm witness; the "
        "moving endpoints construct one original chart and apply the proved Fredholm theorem to that "
        "same chart. Original moving boundary membership and both tangent-plane pullbacks remain in "
        "the returned tuple with the same section and operators, so the claimed universal-surjectivity action is "
        "Formalized. See [the independent build report](native-continuation-universal-build.json) and "
        "[the guarded integration report](native-continuation-universal-integration.json).\n\n")
    expected_referee = old_ref[:old_ref.index(start)] + new_status + old_ref[old_ref.index(anchor):]
    stale = ("Compiler fixes must preserve the contracts reviewed here; fill the acceptance section below\n"
             "from actual completed receipts before publication.")
    require(expected_referee.count(stale) == 1, "Referee completion instruction is ambiguous")
    expected_referee = expected_referee.replace(stale,
        "The accepted sources preserve the contracts reviewed here; the completed independent evidence "
        "and integration guards are recorded below.")
    new_tail = (
        "## Accepted verification evidence\n\n"
        "- Exact proof source: " + PROOF + ".\n"
        "- All nine roots passed fresh strict compiler invocations with warnings treated as errors.\n"
        "- The exhaustive audit enumerates 241 actual-origin declarations "
        "(128 private declarations), in eight implementation origins, and guards all "
        "42 required exported heads. Only propext, Classical.choice and Quot.sound occur recursively.\n"
        "- The independent build report authenticates the completed hosted artifact, the compiler "
        "recipe, every recursive project receipt and all six artifact parts for each fresh strict root.\n"
        "- All 2980 compiled project source files and the three root "
        "configurations match the exact integration checkout. Unrelated latest-main additions are permitted.\n"
        "- The ordinary blueprint builder validates the action/source audit, references, dependency graph "
        "and frozen layout. The integration report records its actual result and byte-preservation guards.\n\n"
        "The same-state Fredholm and native weak-zero chart actions were proved separately upstream. "
        "This contribution attaches the former to the literal original universal derivative. "
        "Regular-member selection, geometric index, compactification, gluing and the full Jain theorem "
        "retain their separate obligations. Historical failed runs remain failed and are not relabelled "
        "as successful.\n")
    expected_referee = expected_referee.split(end_marker)[0] + new_tail
    require(new_ref == expected_referee, "Referee differs beyond exact current acceptance/template edits")

    lean_paths = {p for p in oldtree if p.endswith(".lean")}
    require(lean_paths == {p for p in actual if p.endswith(".lean")}
            and not (lean_paths & changed), "A Lean source changed or was added/removed")
    for p in FROZEN | {"blueprint/archived.html", "blueprint/bundled.html"} | CONFIGS:
        require(p not in changed, "Frozen/archive/configuration file changed: " + p)
    require(integration["frozenSha256"] == {p: actual[p]["sha256"] for p in sorted(FROZEN)},
            "Frozen file report does not match actual bytes")
    def ready(ns):
        return sum(n["status"] == "open" and all(ns[k]["status"] == "proved" for k in n["needs"])
                   for n in ns.values())
    def header(text):
        found = re.findall(r"<header\b[\s\S]*?</header>", text)
        require(len(found) == 1, "Missing/ambiguous main header")
        return found[0]
    expected_header = header(old_bytes("blueprint/index.html").decode())
    for old_token, new_token in (
        ("Formalized (527)", "Formalized (528)"), ("Open (76)", "Open (75)"),
        ("Open with formalized inputs (" + str(ready(bn)) + ")",
         "Open with formalized inputs (" + str(ready(nn)) + ")")):
        require(expected_header.count(old_token) == 1, "Baseline header counts differ")
        expected_header = expected_header.replace(old_token, new_token, 1)
    require(header(raw("blueprint/index.html").decode()) == expected_header,
            "Main header changed beyond actual status/readiness counts")

    outctx = decode((output / "context.json").read_bytes())
    require(outctx["schema"] == "continuation-universal-integrated-output-context/v1"
            and outctx["status"] == "accepted-blueprint-integration-candidate"
            and outctx["integration_head"] == HEAD and outctx["proof_source_commit"] == PROOF
            and outctx["integration_helper_sha256"] == HELPER_SHA
            and outctx["producer_run_id"] == PRODUCER and outctx["review_run_id"] == REVIEW_RUN
            and outctx["reviewer_head"] == build["independent_review"]["reviewer_head"]
            and outctx["status_counts"] == AFTER, "Helper output context differs")
    require(inventory(repo, skip_git=True) == actual and inventory(output) == exported_files,
            "Inputs changed during independent review")
    require(git("rev-parse", "HEAD").decode().strip() == HEAD, "HEAD changed during review")

    result = {
        "schema": "native-continuation-universal-independent-actual-diff/v1",
        "verdict": "PASS",
        "status": "actual-post-helper-diff-verified",
        "parent_commit": HEAD, "integration_head": HEAD, "parent_tree": TREE, "proof_source_commit": PROOF,
        "producer_run_id": PRODUCER, "independent_evidence_review_run_id": REVIEW_RUN,
        "independent_evidence_reviewer_head": build["independent_review"]["reviewer_head"],
        "helper_sha256": HELPER_SHA, "verifier_sha256": sha(Path(__file__).read_bytes()),
        "accepted_paths_sha256": ACCEPTED_PATHS_SHA, "accepted_context_sha256": ACCEPTED_CONTEXT_SHA,
        "build_report_sha256": actual[BUILD]["sha256"],
        "integration_report_sha256": actual[INTEGRATION]["sha256"],
        "blueprint_build_log_sha256": actual[BUILD_LOG]["sha256"],
        "contract_review_sha256": actual[CONTRACT]["sha256"],
        "referee_sha256": actual[REFEREE]["sha256"],
        "graph": {"actions": 608, "arrows": 1408, "before": BEFORE, "after": AFTER,
                  "only_changed_action": ACTION, "other_active_actions_unchanged": 607,
                  "other_catalogue_actions_unchanged": 1109,
                  "ready_open_before": ready(bn), "ready_open_after": ready(nn)},
        "preservation": {
            "original_action_statement_needs_and_witnesses": True,
            "other_607_source_contracts_and_references": True,
            "all_other_source_evidence": True, "all_peer_coordination_paragraphs": True,
            "all_historical_contract_and_referee_records": True,
            "four_frozen_files_and_both_historical_rendered_pages": True,
            "all_lean_sources_unchanged": len(lean_paths),
            "root_configurations_unchanged": 3, "reviewed_source_pins": 36,
            "public_api_heads": 42, "actual_source_checks": 16,
            "only_three_current_count_substrings_changed": True,
            "accepted_evidence_payloads_byte_identical": 25,
            "main_header_policy_and_ready_count": True,
        },
        "audit": {"origins": 8, "declarations": 241, "private": 128,
                  "public_heads": 42, "theorems": 34, "definitions": 8,
                  "axioms": sorted(STANDARD_AXIOMS), "project_closure_sources": 2980},
        "actual_source_sha256": ACTUAL_SHA,
        "same_chart_action_evidence": action["evidence"],
        "current_referee_status": new_status.strip(),
        "helper_export_count": len(exported),
        "helper_output_paths_sha256": sha((output / "paths.json").read_bytes()),
        "helper_output_context_sha256": sha((output / "context.json").read_bytes()),
        "changed_files": [{"path": p, "sha256": actual[p]["sha256"],
                           "git_blob": actual[p]["git_blob"]} for p in sorted(changed)],
        "repository_snapshot_sha256": sha(canonical(actual)),
        "publication_wrapper_path": PUBLICATION_REVIEW,
        "boundary": "Actual post-helper files, exported files and the linked builder log were checked "
                    "against the immutable parent and separately accepted evidence. This verifier did "
                    "not rerun Lean or the blueprint builder or authenticate the GitHub provider itself. "
                    "It changed no repository file, Git object, commit or ref. The later publisher may "
                    "add exactly the separately reviewed publication wrapper; that later addition is "
                    "outside this snapshot and still requires candidate-tree/root review.",
    }
    encoded = (json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode()
    require(len(encoded) <= 20 * 1024, "Review report exceeds the 20KiB bound")
    report_path.parent.mkdir(parents=True, exist_ok=True)
    with report_path.open("xb") as f:
        f.write(encoded)
    print("CONTINUATION_ACTUAL_DIFF_PASS " + json.dumps({
        "schema": result["schema"], "parent": HEAD, "action": ACTION, "status_counts": AFTER,
        "changed_files": len(changed), "report_bytes": len(encoded), "report_sha256": sha(encoded)}))

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for option in ("repo", "integration-output", "accepted-evidence", "helper", "report"):
        parser.add_argument("--" + option, required=True, type=Path)
    arguments = parser.parse_args()
    try:
        main(arguments)
    except Exception as error:
        print("CONTINUATION_ACTUAL_DIFF_FAILED: " + str(error), file=sys.stderr)
        raise SystemExit(1)
