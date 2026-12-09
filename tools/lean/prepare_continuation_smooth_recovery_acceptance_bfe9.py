#!/usr/bin/env python3
"""Prepare exactly one accepted continuation-recovery blueprint update.

This program reads local Git objects and writes only the supplied ephemeral
checkout and an artifact directory. It never fetches, commits, pushes, changes
refs, starts workflows, or treats a compiler receipt as mathematical acceptance.

Default: validate the latest-main baseline and the accepted proof overlay, run
the ordinary blueprint builder, emit a preservation report and a pending input
template, and restore all generated pages. No node status is changed.

--apply additionally requires a published, hash-bound acceptance JSON and its
immutable commit, including affirmative original-contract and author-independent
executable-evidence reviews. It changes only the target's status/evidence record,
its matching catalogue record, and the affected source-audit records; then it
runs the ordinary builder again. Failure restores the transaction's file set.

The caller supplies a full checkout containing latest-main files plus the exact
84a proof/docs overlay. For example, a local noncommitting merge may prepare that
checkout. This script deliberately does not prepare or publish Git branches.
"""
from __future__ import annotations

import argparse
import base64
import collections
import copy
import difflib
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import subprocess
import sys
import traceback
import xml.etree.ElementTree as ET

ACTION = "continuation-maps--breaking-smooth-recovery"
PRODUCER = "continuation-maps--breaking-coherent-corrections"
RECORD_KEY = "continuationSmoothRecoveryBfe9"
PROOF_COMMIT = "84a38cf7e411084a7c2b0c036bb61591786d3087"
PROOF_TREE = "d7f9b32ca572c818e4e1e064ef5894ead74d3224"
PRODUCER_RUN = "48297215790"
PRODUCER_ATTEMPT = "1"
CONTROLLER_COMMIT = "c427c3fa47fab76cd29325efb37f8cfe42a77939"
ORIGINAL_NODE_SHA256 = "64cc6ba3cd3abdb5eb9dc115ef18b5839fa610a4ebc14683b6fbb4ceb0ec325d"
ORIGINAL_STATEMENT_SHA256 = "f8952c2d2520e8d0250ca1cf8fbee42fb04d4e0d2270ef680fcb769bd37a5c12"
ORIGINAL_ASSUMPTIONS_SHA256 = "7227efad1dd1b5ba599358ba7d4b55eadaa7f4d46c7ed84216931735fac14ce9"
ORIGINAL_NEEDS = [
    PRODUCER, "continuation-analysis--native-local-zeros",
    "continuation-analysis--end-jets",
]
PREFIX = "JainFirst/Unconditional/ContinuationSmoothRecovery/"
MODULE_PREFIX = "JainFirst.Unconditional.ContinuationSmoothRecovery."
IMPLEMENTATIONS = [
    "Weak", "Interior", "Boundary", "Ends", "Interfaces",
    "Compact", "Moving", "Paper", "Consumer",
]
OWNED = [PREFIX + name + ".lean" for name in IMPLEMENTATIONS + ["Audit"]]
ROOTS = [MODULE_PREFIX + name for name in IMPLEMENTATIONS]
AUDIT_MODULE = MODULE_PREFIX + "Audit"
MANIFEST = "ci/lean/contributions/continuation-smooth-recovery-20261209-bfe9.json"
CHECKER = "tools/lean/continuation_smooth_recovery_evidence_bfe9.py"
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
SOURCE_AUDIT = "blueprint/evidence/complete-source-audit.json"
HISTORY = "blueprint/atomic/history/continuation-smooth-recovery-bfe9-before.json"
GENERATED = [
    "blueprint/index.html", "blueprint/dependency_graph.svg",
    "blueprint/archived.html", "blueprint/bundled.html",
]
MUTABLE = [MILESTONES, CATALOGUE, SOURCE_AUDIT, HISTORY] + GENERATED
CONFIGS = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/lean/ci.py"]
FROZEN_PINS = {
    "blueprint/build.py": "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3",
    "blueprint/frozen.json": "cbe9b2f0213916cf2882c568f8c78b613254eee8772c0a9eea98fe1856b720cf",
    "blueprint/frozen_layout.json": "72ecff169eb02a82e2b6055683e5246293bb5f9bc527c28cf815910944e5692c",
    "blueprint/frozen.lock.json": "0bd8bdceb04b6c364035399d40b5f8eb1afa510adbe53563efc57ab8114cc6d3",
    "blueprint/layout_areas.json": "3335c4f8db7bdbb01fd60f3d2630a7a0b3ffa872005ee337baac9c58ca12b43a",
}
PROTECTED = list(FROZEN_PINS) + ["blueprint/template.html"]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONDITIONAL_HYPOTHESIS = (
    "One fixed coherent continuation correction family C for the original required "
    "continuation problems and allowed breakings, with its original common threshold N "
    "and supplied states x_{b,R}, which are regional zeros of the same retained restored "
    "completed preglue sections at every R >= N and the original weight. Every conclusion "
    "concerns those same states, retained frame families, literal tube maps, full chord "
    "paths and boundary tracks; neither C nor its threshold is replaced."
)
SCOPE = (
    "Every regional zero of the original restored continuation preglue section, with the "
    "same supplied frame family and state, for all nine PaperContinuation constructors, "
    "every stored family member, both breaking signs and both moving directions. "
    "The literal restored map is smooth on the closed strip, satisfies the full "
    "compactified boundary including all four corners, retains both full chord paths, "
    "and converges uniformly in chord time to input x at +infinity and output y at "
    "-infinity. The coherent consumer retains the supplied family, states and threshold."
)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def action_digest(value):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    record = {key: item for key, item in value.items() if key not in generated}
    return sha256(json.dumps(record, ensure_ascii=False, sort_keys=True).encode("utf-8"))


def exact_object_digest(value):
    return sha256(json.dumps(value, ensure_ascii=False, sort_keys=True).encode("utf-8"))


def safe_path(root, name):
    require(isinstance(name, str) and name, "Empty or non-string repository path")
    pure = PurePosixPath(name)
    require(not pure.is_absolute() and ".." not in pure.parts and str(pure) == name,
            "Unsafe repository path: " + name)
    path = (root / name).resolve()
    require(path.is_relative_to(root), "Repository path escapes checkout: " + name)
    return path


def read_file(root, name):
    path = safe_path(root, name)
    require(path.is_file(), "Missing required full-checkout file: " + name)
    return path.read_bytes()


def write_file(root, name, data):
    path = safe_path(root, name)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def git(root, *args):
    result = subprocess.run(
        ["git", "-C", str(root), *args], stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, check=False,
    )
    require(result.returncode == 0,
            "Local Git read failed (" + " ".join(args) + "): " +
            result.stderr.decode("utf-8", "replace")[-2000:])
    return result.stdout


def git_tree(root, ref):
    result = {}
    for entry in git(root, "ls-tree", "-r", "-z", ref).split(b"\0"):
        if not entry:
            continue
        meta, raw_name = entry.split(b"\t", 1)
        mode, kind, oid = meta.decode("ascii").split(" ")
        result[raw_name.decode("utf-8")] = {"mode": mode, "kind": kind, "sha": oid}
    return result


def git_file(root, ref, name):
    return git(root, "show", ref + ":" + name)


def git_commit(root, ref):
    require(bool(re.fullmatch(r"[0-9a-f]{40}", ref)), "Use a full immutable commit SHA")
    actual = git(root, "rev-parse", ref + "^{commit}").decode("ascii").strip()
    require(actual == ref, "Git commit did not resolve exactly")
    return git(root, "rev-parse", ref + "^{tree}").decode("ascii").strip()


def project_source(name):
    return name.endswith(".lean") and (name == "JainFirst.lean" or name.startswith("JainFirst/"))


def verify_sources(root, main_tree, proof_tree):
    before = {}
    for name, entry in main_tree.items():
        if project_source(name):
            require(entry["kind"] == "blob", "Unexpected project-source Git type: " + name)
            raw = read_file(root, name)
            require(blob_sha(raw) == entry["sha"], "Pre-existing main Lean source changed: " + name)
            before[name] = entry["sha"]
    require(before, "Main project-source inventory is empty")

    for name in OWNED + [MANIFEST, CHECKER]:
        require(name in proof_tree, "Accepted proof is missing owned support: " + name)
        require(blob_sha(read_file(root, name)) == proof_tree[name]["sha"],
                "Accepted proof overlay differs: " + name)

    config_report = {}
    for name in CONFIGS:
        require(name in main_tree and name in proof_tree, "Missing configuration: " + name)
        require(main_tree[name]["sha"] == proof_tree[name]["sha"],
                "Main/proof configuration changed; compiler evidence needs reconciliation: " + name)
        raw = read_file(root, name)
        require(blob_sha(raw) == proof_tree[name]["sha"], "Working configuration differs: " + name)
        config_report[name] = {"gitBlob": proof_tree[name]["sha"], "sha256": sha256(raw)}

    manifest = json.loads(read_file(root, MANIFEST))
    require(manifest["action"] == ACTION and manifest["roots"] == ROOTS and
            manifest["audits"] == [AUDIT_MODULE], "Contribution manifest scope changed")
    import_pattern = re.compile(
        r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_'.]+)", re.M)
    pending = ROOTS + [AUDIT_MODULE]
    closure = {}
    while pending:
        module = pending.pop()
        if module in closure:
            continue
        name = module.replace(".", "/") + ".lean"
        require(name in proof_tree, "Missing accepted project import: " + module)
        raw = read_file(root, name)
        oid = blob_sha(raw)
        require(oid == proof_tree[name]["sha"],
                "Transitive source changed since accepted compiler evidence: " + name)
        closure[module] = {"path": name, "gitBlob": oid, "sha256": sha256(raw)}
        for imported in import_pattern.findall(raw.decode("utf-8")):
            if imported == "JainFirst" or imported.startswith("JainFirst."):
                pending.append(imported)
    require(len(closure) == 3092,
            "Project import closure differs from reviewed 3092-module inventory; investigate")
    closure_paths = {item["path"] for item in closure.values()}
    peer_delta = [
        name for name in sorted(set(main_tree) | set(proof_tree))
        if project_source(name) and not name.startswith(PREFIX)
        and main_tree.get(name, {}).get("sha") != proof_tree.get(name, {}).get("sha")
    ]
    require(not (set(peer_delta) & closure_paths),
            "Latest-main peer changes touch the accepted proof dependency closure")
    return {
        "preexistingMainProjectSources": len(before),
        "preexistingMainProjectSourceBlobs": before,
        "projectImportClosureModules": len(closure),
        "projectImportClosure": dict(sorted(closure.items())),
        "peerProjectDifferencesOutsideClosure": peer_delta,
        "configurations": config_report,
        "allPreexistingMainProjectSourcesPreserved": True,
        "allAcceptedTransitiveSourcesPreserved": True,
        "ownedRoots": 10,
        "implementationOrigins": 9,
    }


def nodes_by_id(data):
    nodes = data["nodes"]
    result = {node["id"]: node for node in nodes}
    require(len(result) == len(nodes), "Duplicate node ID")
    return result


def check_original_contract(data, catalogue, source_audit):
    nodes = nodes_by_id(data)
    candidates = nodes_by_id(catalogue)
    require(ACTION in nodes and ACTION in candidates, "Target action absent")
    node = nodes[ACTION]
    require(node == candidates[ACTION], "Milestones/catalogue target differs before update")
    require(exact_object_digest(node) == ORIGINAL_NODE_SHA256,
            "Original target object changed; independent contract re-review required")
    require(node["status"] == "open", "Target is no longer the claimed Open action")
    require(sha256(node["statement"].encode("utf-8")) == ORIGINAL_STATEMENT_SHA256,
            "Original statement changed")
    require(sha256(node["assumptions"].encode("utf-8")) == ORIGINAL_ASSUMPTIONS_SHA256,
            "Original assumptions changed")
    require(node["needs"] == ORIGINAL_NEEDS, "Original prerequisite arrows changed")
    require(nodes[PRODUCER]["status"] != "proved",
            "Original coherent producer is now proved; review target status afresh")
    require(all(nodes[name]["status"] == "proved" for name in ORIGINAL_NEEDS if name != PRODUCER),
            "An additional original prerequisite is unfinished; reassess conditional scope")
    require(source_audit["activeContracts"][ACTION]["nodeSha256"] == ORIGINAL_NODE_SHA256,
            "Original source-review contract differs")
    require(data["meta"].get("sourceAudit") == "evidence/complete-source-audit.json",
            "Unexpected source-audit location")
    require(RECORD_KEY not in source_audit and
            RECORD_KEY not in catalogue.get("sourceEvidence", {}),
            "Acceptance record already exists; do not overwrite a parallel update")
    return node


def verify_baseline(root, main_ref, main_tree):
    names = [MILESTONES, CATALOGUE, SOURCE_AUDIT] + PROTECTED + GENERATED
    baseline = {}
    for name in names:
        require(name in main_tree, "Baseline missing: " + name)
        expected = git_file(root, main_ref, name)
        actual = read_file(root, name)
        require(actual == expected, "Working baseline is not exact latest main: " + name)
        baseline[name] = actual
    for name, digest in FROZEN_PINS.items():
        require(sha256(baseline[name]) == digest,
                "Qualified frozen builder/layout baseline changed: " + name)
    # Manuscripts are preserved from the selected latest-main Git object.
    manuscripts = {}
    for name, entry in main_tree.items():
        if name.endswith((".tex", ".bib", ".pdf")) and entry["kind"] == "blob":
            raw = read_file(root, name)
            require(blob_sha(raw) == entry["sha"], "Manuscript file changed: " + name)
            manuscripts[name] = {"gitBlob": entry["sha"], "sha256": sha256(raw)}
    require(manuscripts, "No manuscript files found in full checkout")
    return baseline, manuscripts


def inspect_required_heads(root):
    audit = read_file(root, PREFIX + "Audit.lean").decode("utf-8")
    tick = re.escape(chr(96))
    scopes = re.findall(
        r"\(" + tick + r"(JainFirst\.Unconditional\.ContinuationSmoothRecovery\.[A-Za-z_][A-Za-z_0-9]*), #\[(.*?)\]\)",
        audit, re.S)
    require(len(scopes) == 9 and {owner for owner, _ in scopes} == set(ROOTS),
            "Audit implementation-origin scope changed")
    checks = []
    observed = set()
    for owner, body in scopes:
        name = owner.replace(".", "/") + ".lean"
        source = read_file(root, name).decode("utf-8")
        declarations = re.findall(
            r"\(" + tick + r"(JainFirst\.[A-Za-z_][A-Za-z_0-9.]*), " + '"([a-z]+)"' + r"\)",
            body)
        require(declarations, "Audit origin lacks required exported heads: " + owner)
        for declaration, kind in declarations:
            require(declaration not in observed, "Repeated audited public head")
            observed.add(declaration)
            short = declaration
            for namespace in (
                "JainFirst.Unconditional.ContinuationBreakingFrames.",
                MODULE_PREFIX,
            ):
                if short.startswith(namespace):
                    short = short[len(namespace):]
                    break
            match = re.search(
                r"^(?:public\s+)?(?:noncomputable\s+)?(?:theorem|def|structure|inductive)\s+" +
                re.escape(short) + r"(?=\s|\(|:)", source, re.M)
            require(match is not None, "Required declaration not found in owner source: " + declaration)
            checks.append({
                "path": name,
                "declaration": declaration,
                "kind": kind,
                "line": source[:match.start()].count("\n") + 1,
                "role": "statement",
                "materialHypotheses": (
                    "The original retained section, frame family, weight, regional zero and "
                    "literal supplied state; geometric hypotheses are instantiated for the "
                    "original PaperContinuation constructors. See the accepted original-contract "
                    "review and actual exported type inventory for the precise declaration."
                ),
            })
    require(len(observed) == 22, "Expected exactly 22 required public heads")
    audit_line = re.search(r"^run_cmd do\s*$", audit, re.M)
    require(audit_line is not None, "Missing exhaustive audit command")
    checks.append({
        "path": PREFIX + "Audit.lean",
        "declaration": "run_cmd: exhaustive actual-origin/public-head/kind/type/recursive-axiom audit",
        "line": audit[:audit_line.start()].count("\n") + 1,
        "role": "verification",
        "materialHypotheses": (
            "All declarations actually owned by the nine implementation modules, including "
            "private/generated declarations; 22 required public heads with their actual types "
            "and kinds; recursive axioms restricted to propext, Classical.choice and Quot.sound."
        ),
    })
    return checks


def accepted_file(root, commit, record):
    require(isinstance(record, dict), "Evidence file record must be an object")
    name = record.get("path")
    digest = record.get("sha256")
    require(isinstance(digest, str) and bool(re.fullmatch(r"[0-9a-f]{64}", digest)),
            "Evidence file requires an exact SHA256")
    raw = read_file(root, name)
    require(sha256(raw) == digest, "Accepted evidence file hash differs: " + name)
    require(raw == git_file(root, commit, name),
            "Evidence file is not the exact published acceptance-commit version: " + name)
    return {"path": name, "sha256": digest, "bytes": len(raw), "gitBlob": blob_sha(raw)}


def verify_acceptance(root, path, commit):
    git_commit(root, commit)
    raw = read_file(root, path)
    require(raw == git_file(root, commit, path),
            "Acceptance input must be the exact already-published immutable-commit file")
    data = json.loads(raw)
    require(data.get("schema") == "jain-bfe9-target-acceptance-input-v1",
            "Wrong acceptance schema")
    require(data.get("action") == ACTION and data.get("proofCommit") == PROOF_COMMIT and
            data.get("proofTree") == PROOF_TREE, "Acceptance has different action/proof pins")
    for flag in (
        "compilerEvidenceAccepted", "originalContractAccepted",
        "authorIndependentReviewAccepted",
    ):
        require(data.get(flag) is True, "Acceptance gate is not affirmative: " + flag)
    require(str(data.get("producerRun")) == PRODUCER_RUN and
            str(data.get("producerAttempt")) == PRODUCER_ATTEMPT,
            "Acceptance must bind the successful final producer run/attempt")
    require(data.get("requiredPublicHeads") == 22, "Wrong accepted required-public count")
    for field in ("allOriginDeclarations", "privateDeclarations"):
        require(isinstance(data.get(field), int) and not isinstance(data[field], bool),
                "Missing actual accepted declaration count: " + field)
    require(data["allOriginDeclarations"] >= 22 and
            0 <= data["privateDeclarations"] <= data["allOriginDeclarations"],
            "Invalid accepted declaration counts")
    axioms = data.get("recursiveAxioms")
    require(isinstance(axioms, list) and len(axioms) == len(set(axioms)) and
            set(axioms) <= STANDARD_AXIOMS,
            "Acceptance includes unsupported or duplicate recursive axioms")
    verification = accepted_file(root, commit, data.get("verification"))
    reviews = data.get("reviews")
    require(isinstance(reviews, list) and reviews, "Missing accepted reviews")
    kinds = [entry.get("kind") for entry in reviews]
    require(len(kinds) == len(set(kinds)), "Duplicate acceptance-review kind")
    require({"original-contract", "executable-evidence"} <= set(kinds),
            "Both original-contract and executable-evidence reviews are required")
    checked_reviews = []
    for review in reviews:
        require(review.get("accepted") is True, "A required review is not accepted")
        checked_reviews.append(dict(accepted_file(root, commit, review), kind=review["kind"],
                                    accepted=True))
    data = copy.deepcopy(data)
    data["verification"] = verification
    data["reviews"] = checked_reviews
    data["acceptanceInput"] = {
        "path": path, "sha256": sha256(raw), "gitBlob": blob_sha(raw), "commit": commit,
    }
    return data


def pending_template():
    return {
        "schema": "jain-bfe9-target-acceptance-input-v1",
        "action": ACTION,
        "proofCommit": PROOF_COMMIT,
        "proofTree": PROOF_TREE,
        "producerRun": PRODUCER_RUN,
        "producerAttempt": PRODUCER_ATTEMPT,
        "compilerEvidenceAccepted": False,
        "originalContractAccepted": False,
        "authorIndependentReviewAccepted": False,
        "requiredPublicHeads": 22,
        "allOriginDeclarations": None,
        "privateDeclarations": None,
        "recursiveAxioms": [],
        "verification": {"path": "PENDING", "sha256": "PENDING"},
        "reviews": [
            {"kind": "original-contract", "accepted": False,
             "path": "PENDING", "sha256": "PENDING"},
            {"kind": "executable-evidence", "accepted": False,
             "path": "PENDING", "sha256": "PENDING"},
        ],
    }


def extract_header(raw):
    match = re.search(r"<header(?:\s[^>]*)?>.*?</header>", raw.decode("utf-8"), re.S)
    require(match is not None, "Rendered blueprint is missing its header")
    return match.group(0)


def expected_header(template, data):
    counts = collections.Counter(node["status"] for node in data["nodes"])
    status_names = [
        ("proved", "Formalized"), ("partial", "Partial"),
        ("open", "Open"), ("conditional", "Conditional"),
    ]
    legend = "\n".join(
        '    <span><i class="key ' + status + '"></i>' + label +
        " (" + str(counts[status]) + ")</span>"
        for status, label in status_names if counts[status]
    )
    nodes = nodes_by_id(data)
    ready = sum(
        node["status"] == "open" and all(nodes[item]["status"] == "proved" for item in node["needs"])
        for node in data["nodes"]
    )
    if ready:
        legend += (
            '\n    <span><i class="key inputs-formalized"></i>'
            "Open with formalized inputs (" + str(ready) + ")</span>"
        )
    header = extract_header(template)
    require(header.count("<!--BLUEPRINT_LEGEND-->") == 1, "Header template changed")
    return header.replace("<!--BLUEPRINT_LEGEND-->", legend)


def index_payload(raw):
    text = raw.decode("utf-8")
    marker = "const data = "
    require(text.count(marker) == 1, "Actual blueprint index payload marker changed")
    payload, end = json.JSONDecoder().raw_decode(text.split(marker, 1)[1])
    require(isinstance(payload, dict) and "nodes" in payload, "Invalid actual index payload")
    return payload


def verify_rendered_peer_nodes(before, after):
    old_nodes, new_nodes = nodes_by_id(before), nodes_by_id(after)
    require(old_nodes.keys() == new_nodes.keys(), "Actual index node set changed")
    require([n["id"] for n in before["nodes"]] == [n["id"] for n in after["nodes"]],
            "Actual index node order changed")
    for name in old_nodes:
        if name != ACTION:
            require(old_nodes[name] == new_nodes[name],
                    "A peer's actual rendered node or generated source/reference data changed: " + name)
    require(set(before) == set(after), "Actual index top-level payload fields changed")
    require({k: v for k, v in before.items() if k not in {"nodes", "meta"}} ==
            {k: v for k, v in after.items() if k not in {"nodes", "meta"}},
            "Actual index global mathematical reference data changed")
    generated_meta = {"generated", "source_digest"}
    require({k: v for k, v in before["meta"].items() if k not in generated_meta} ==
            {k: v for k, v in after["meta"].items() if k not in generated_meta},
            "Actual index metadata changed beyond rebuild time/source digest")
    for field in ("statement", "assumptions", "needs", "id", "title", "group",
                  "legacyId", "paper", "paperLabel"):
        require(old_nodes[ACTION][field] == new_nodes[ACTION][field],
                "Actual rendered original contract changed: " + field)
    require(new_nodes[ACTION]["status"] == "conditional" and
            new_nodes[ACTION]["conditionalOn"] ==
            [{"node": PRODUCER, "hypothesis": CONDITIONAL_HYPOTHESIS}],
            "Actual rendered target status/conditional premise differs")
    return {
        "otherRenderedNodesIncludingSourceAndReferenceDataPreserved": len(old_nodes) - 1,
        "actualRenderedTargetContractPreserved": True,
        "onlyGeneratedTimeAndSourceDigestChangedInRenderedMeta": True,
    }


def svg_geometry(raw):
    root = ET.fromstring(raw)
    namespace = "{http://www.w3.org/2000/svg}"
    geometric = {
        "x", "y", "x1", "x2", "y1", "y2", "cx", "cy", "rx", "ry", "r",
        "width", "height", "viewBox", "points", "d", "transform", "text-anchor",
    }
    result = {}
    for group in root.iter(namespace + "g"):
        if group.get("class") not in {"node", "edge"}:
            continue
        title = group.find(namespace + "title")
        key = group.get("id") or (title.text if title is not None else None)
        require(key is not None and key not in result, "Invalid SVG geometry key")
        result[key] = [
            (element.tag, {key: value for key, value in element.attrib.items() if key in geometric},
             element.text if element.tag == namespace + "text" else None)
            for element in group.iter()
        ]
    require(result, "SVG has no graph geometry")
    return result


def run_builder(root, output, label, data, template, protected):
    environment = dict(os.environ)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    result = subprocess.run(
        [sys.executable, "blueprint/build.py"], cwd=root, env=environment,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600, check=False,
    )
    log = output / (label + "-build.log")
    log.write_bytes(result.stdout)
    require(result.returncode == 0,
            "Normal blueprint builder failed; see " + log.name + ": " +
            result.stdout.decode("utf-8", "replace")[-3000:])
    for name, raw in protected.items():
        require(read_file(root, name) == raw, "Builder changed protected baseline: " + name)
    require(extract_header(read_file(root, "blueprint/index.html")) ==
            expected_header(template, data),
            "Actual rebuilt header differs from the preserved template and computed status legend")
    return {
        "command": [sys.executable, "blueprint/build.py"],
        "exitCode": result.returncode,
        "log": log.name,
        "logSha256": sha256(result.stdout),
        "generatedFiles": {
            name: {"sha256": sha256(read_file(root, name)), "gitBlob": blob_sha(read_file(root, name))}
            for name in GENERATED
        },
        "headerPolicyPreserved": True,
        "legendRecomputedFromActualStatuses": True,
    }


def replace_target(data, target):
    result = copy.deepcopy(data)
    for index, node in enumerate(result["nodes"]):
        if node["id"] == ACTION:
            result["nodes"][index] = copy.deepcopy(target)
            return result
    raise RuntimeError("Target not found while replacing")


def prepare_update(root, data, catalogue, audit, acceptance, main_ref, main_tree_sha, checks):
    original = nodes_by_id(data)[ACTION]
    target = copy.deepcopy(original)
    target["status"] = "conditional"
    target["conditionalOn"] = [{"node": PRODUCER, "hypothesis": CONDITIONAL_HYPOTHESIS}]
    target["files"] = list(OWNED)
    target["evidence"] = (
        "Conditional solely on continuation-maps--breaking-coherent-corrections. "
        + SCOPE + " The original coherent producer remains unfinished. This action does "
        "not assert a physical-equation or finite-energy recovery result. "
        "Exact source-bound fresh compilation, exhaustive origin/public-type/recursive-axiom "
        "auditing and accepted author-independent original-contract/evidence reviews are "
        "recorded in " + acceptance["verification"]["path"] + "."
    )
    require({k: v for k, v in target.items() if k not in {"status", "files", "evidence", "conditionalOn"}}
            == {k: v for k, v in original.items() if k not in {"status", "files", "evidence", "conditionalOn"}},
            "Mathematical target contract changed")
    new_data = replace_target(data, target)
    new_catalogue = replace_target(catalogue, target)
    new_audit = copy.deepcopy(audit)
    hashes = {name: sha256(read_file(root, name)) for name in OWNED}
    record = {
        "action": ACTION,
        "status": "conditional",
        "current": True,
        "acceptance": "accepted-original-continuation-smooth-recovery-conditional-on-original-producer",
        "proofSourceCommit": PROOF_COMMIT,
        "proofTree": PROOF_TREE,
        "controllerCommit": CONTROLLER_COMMIT,
        "mainBaselineCommit": main_ref,
        "mainBaselineTree": main_tree_sha,
        "producerRun": PRODUCER_RUN,
        "producerAttempt": PRODUCER_ATTEMPT,
        "sourcePullRequest": 142,
        "freshOwnedRoots": 10,
        "implementationOrigins": 9,
        "requiredPublicHeads": 22,
        "allOriginDeclarations": acceptance["allOriginDeclarations"],
        "privateDeclarations": acceptance["privateDeclarations"],
        "distinctAxioms": sorted(acceptance["recursiveAxioms"]),
        "verification": acceptance["verification"],
        "reviews": acceptance["reviews"],
        "acceptanceInput": acceptance["acceptanceInput"],
        "conditionalOn": target["conditionalOn"],
        "originalActionSha256": ORIGINAL_NODE_SHA256,
        "originalStatementSha256": ORIGINAL_STATEMENT_SHA256,
        "originalAssumptionsSha256": ORIGINAL_ASSUMPTIONS_SHA256,
        "originalPrerequisites": ORIGINAL_NEEDS,
        "originalActionHistory": HISTORY,
        "scope": SCOPE,
        "remainingBoundary": (
            "Construction of the original coherent correction family remains unfinished. "
            "The original physical-equation and energy actions remain separate. No manuscript edit."
        ),
        "originalStatementAssumptionsAndNeedsPreserved": True,
        "allOtherActionsPreserved": True,
        "frozenStructureAndGeometryPreserved": True,
        "failedAttemptsAreNotAcceptance": True,
        "records": [
            {"path": name, "sourceSha256": hashes[name], "activeSupport": [ACTION]}
            for name in OWNED
        ],
    }
    contract = copy.deepcopy(new_audit["activeContracts"][ACTION])
    contract["nodeSha256"] = action_digest(target)
    contract["reviewBasis"] = list(contract["reviewBasis"]) + [RECORD_KEY]
    contract["sourceChecks"] = checks
    new_audit["activeContracts"][ACTION] = contract
    for name, digest in hashes.items():
        if name in new_audit["sourceSha256"]:
            require(new_audit["sourceSha256"][name] == digest, "Existing source fingerprint conflicts")
        new_audit["sourceSha256"][name] = digest
    new_audit[RECORD_KEY] = copy.deepcopy(record)
    counts = dict(collections.Counter(node["status"] for node in new_data["nodes"]))
    new_audit["statusCounts"] = counts
    new_audit["activeNodeCount"] = len(new_data["nodes"])
    new_audit["activeEdgeCount"] = sum(len(node["needs"]) for node in new_data["nodes"])
    new_catalogue.setdefault("sourceEvidence", {})[RECORD_KEY] = copy.deepcopy(record)
    history = {
        "schema": "jain-bfe9-original-action-history-v1",
        "action": ACTION,
        "mainBaselineCommit": main_ref,
        "mainBaselineTree": main_tree_sha,
        "originalActionSha256": ORIGINAL_NODE_SHA256,
        "node": copy.deepcopy(original),
        "sourceReview": copy.deepcopy(audit["activeContracts"][ACTION]),
    }
    require(not safe_path(root, HISTORY).exists(), "Historical target snapshot already exists")
    return new_data, new_catalogue, new_audit, history, target


def verify_only_target_objects(old_data, new_data, old_cat, new_cat, old_audit, new_audit):
    old_nodes, new_nodes = nodes_by_id(old_data), nodes_by_id(new_data)
    require(old_nodes.keys() == new_nodes.keys(), "Active node set changed")
    require([n["id"] for n in old_data["nodes"]] == [n["id"] for n in new_data["nodes"]],
            "Active node order changed")
    for name in old_nodes:
        if name != ACTION:
            require(old_nodes[name] == new_nodes[name], "Peer action changed: " + name)
    require(old_data["meta"] == new_data["meta"], "Global blueprint metadata changed")
    old_candidates, new_candidates = nodes_by_id(old_cat), nodes_by_id(new_cat)
    require(old_candidates.keys() == new_candidates.keys(), "Catalogue node set changed")
    require([n["id"] for n in old_cat["nodes"]] == [n["id"] for n in new_cat["nodes"]],
            "Catalogue node order changed")
    for name in old_candidates:
        if name != ACTION:
            require(old_candidates[name] == new_candidates[name], "Peer catalogue action changed: " + name)
    require(new_nodes[ACTION] == new_candidates[ACTION], "Target records differ")
    for key in old_cat:
        if key == "nodes":
            continue
        if key == "sourceEvidence":
            require({k: v for k, v in new_cat[key].items() if k != RECORD_KEY} == old_cat[key],
                    "Existing catalogue source evidence changed")
        else:
            require(old_cat[key] == new_cat[key], "Unexpected catalogue field changed")
    for key, value in old_audit.items():
        if key == "activeContracts":
            require({k: v for k, v in new_audit[key].items() if k != ACTION} ==
                    {k: v for k, v in value.items() if k != ACTION},
                    "Other source-review contracts changed")
        elif key == "sourceSha256":
            require(all(new_audit[key].get(name) == digest for name, digest in value.items()),
                    "A pre-existing source fingerprint changed")
            require(set(new_audit[key]) - set(value) <= set(OWNED), "Unrelated source fingerprint added")
        elif key not in {"statusCounts", "activeNodeCount", "activeEdgeCount"}:
            require(new_audit[key] == value, "Unrelated source-audit record changed: " + key)
    require(set(new_audit) - set(old_audit) == {RECORD_KEY}, "Unexpected source-audit record added")
    require(set(new_cat) == set(old_cat), "Unexpected catalogue top-level field added")
    return {
        "otherActiveNodesPreserved": len(old_nodes) - 1,
        "allOtherCatalogueNodesPreserved": True,
        "allOtherSourceReviewContractsPreserved": True,
        "allPriorSourceFingerprintsPreserved": True,
        "globalMetadataPreserved": True,
        "originalTargetStatementAssumptionsNeedsAndIdentityPreserved": True,
        "addedActions": [],
        "retiredActions": [],
        "arrowsAdded": 0,
        "arrowsRemoved": 0,
    }


def identity(data):
    text = data.decode("utf-8")
    return {
        "git_blob_sha1": blob_sha(data), "sha256": sha256(data),
        "utf8_bytes": len(data), "utf16_units": len(text.encode("utf-16-le")) // 2,
    }


def transfer_patch(path, base_ref, before, after):
    """Produce original-text UTF16 offsets, tested by exact UTF16 reconstruction."""
    left, right = before.decode("utf-8"), after.decode("utf-8")
    edits = []
    if left != right:
        prefix = 0
        limit = min(len(left), len(right))
        while prefix < limit and left[prefix] == right[prefix]:
            prefix += 1
        suffix = 0
        while suffix < limit - prefix and left[len(left)-1-suffix] == right[len(right)-1-suffix]:
            suffix += 1
        left_end = len(left) - suffix
        right_end = len(right) - suffix
        a = [item for item in re.split(r"(?<=[\n,{}])", left[prefix:left_end]) if item]
        b = [item for item in re.split(r"(?<=[\n,{}])", right[prefix:right_end]) if item]
        ao, bo = [0], [0]
        for item in a:
            ao.append(ao[-1] + len(item))
        for item in b:
            bo.append(bo[-1] + len(item))
        for tag, i, j, k, l in difflib.SequenceMatcher(a=a, b=b, autojunk=True).get_opcodes():
            if tag == "equal":
                continue
            start, end = prefix + ao[i], prefix + ao[j]
            replacement = right[prefix+bo[k]:prefix+bo[l]]
            old = left[start:end]
            front = 0
            while front < min(len(old), len(replacement)) and old[front] == replacement[front]:
                front += 1
            old, replacement, start = old[front:], replacement[front:], start + front
            back = 0
            while back < min(len(old), len(replacement)) and old[len(old)-1-back] == replacement[len(replacement)-1-back]:
                back += 1
            if back:
                replacement, end = replacement[:-back], end - back
            if start == end and not replacement:
                continue
            if edits and edits[-1][1] == start:
                previous = edits.pop()
                edits.append((previous[0], end, previous[2] + replacement))
            else:
                edits.append((start, end, replacement))
    chunks, cursor = [], 0
    for start, end, replacement in edits:
        require(cursor <= start <= end <= len(left), "Invalid transfer opcode")
        chunks.extend([left[cursor:start], replacement])
        cursor = end
    chunks.append(left[cursor:])
    require("".join(chunks) == right, "Codepoint transfer reconstruction failed")
    boundaries = sorted({point for start, end, _ in edits for point in (start, end)})
    offsets, cursor, total = {}, 0, 0
    for point in boundaries:
        total += len(left[cursor:point].encode("utf-16-le")) // 2
        offsets[point] = total
        cursor = point
    ops = [{"start": offsets[start], "end": offsets[end], "text": replacement}
           for start, end, replacement in edits]
    encoded, chunks, cursor = left.encode("utf-16-le"), [], 0
    for op in ops:
        chunks.extend([encoded[2*cursor:2*op["start"]], op["text"].encode("utf-16-le")])
        cursor = op["end"]
    chunks.append(encoded[2*cursor:])
    reconstructed = b"".join(chunks).decode("utf-16-le").encode("utf-8")
    require(reconstructed == after, "JavaScript UTF16-slice transfer reconstruction failed")
    return {
        "schema": "jain-bfe9-utf16-transfer-patch-v1", "path": path, "base_ref": base_ref,
        "baseline": identity(before), "result": identity(after), "ops": ops,
    }


def transfer_self_test():
    fixtures = [
        ("", "new"), ("old", ""), ("same", "same"),
        ("a\r\nb\r\n", "a\r\nB\r\n"),
        ("before \U0001f600 middle \U0001f642 end", "before \U0001f642 changed \U0001f600 end"),
        ('{"a":1,"b":{"c":"same"},"d":5}', '{"a":2,"b":{"c":"same"},"d":6}'),
    ]
    for before, after in fixtures:
        patch = transfer_patch("fixture", "fixture", before.encode(), after.encode())
        require(json.loads(json_bytes(patch)) == patch, "Transfer JSON round trip failed")
    return len(fixtures)


def emit_files(root, output, baseline, main_ref):
    records = []
    for name in MUTABLE:
        path = safe_path(root, name)
        if not path.exists():
            continue
        current = path.read_bytes()
        previous = baseline.get(name)
        if current == previous:
            continue
        artifact_name = "files/" + name
        write_file(output, artifact_name, current)
        record = {
            "path": name, "artifactPath": artifact_name,
            "before": None if previous is None else identity(previous),
            "after": identity(current),
        }
        if previous is not None and max(len(previous), len(current)) >= 100000:
            patch = transfer_patch(name, main_ref, previous, current)
            patch_name = "patches/" + name.replace("/", "__") + ".json"
            patch_raw = json_bytes(patch)
            write_file(output, patch_name, patch_raw)
            record["transferPatch"] = {
                "path": patch_name, "bytes": len(patch_raw),
                "sha256": sha256(patch_raw), "operations": len(patch["ops"]),
            }
        records.append(record)
    return records


def emit_delivery_stdout(root, output, report):
    """Emit only compact complete payloads after all preservation gates pass."""
    compact = {
        "passed": True,
        "applied": report["applied"],
        "action": ACTION,
        "mainCommit": report["mainCommit"],
        "mainTree": report["mainTree"],
        "proofCommit": PROOF_COMMIT,
        "proofTree": PROOF_TREE,
        "sourceClosureModules": report["sourcePreservation"]["projectImportClosureModules"],
        "preexistingMainProjectSources": report["sourcePreservation"]["preexistingMainProjectSources"],
        "peerProjectDifferencesOutsideClosure": report["sourcePreservation"]["peerProjectDifferencesOutsideClosure"],
        "qualifiedFrozenBaseline": report["qualifiedFrozenBaseline"],
        "requiredPublicHeads": 22,
        "statusCountsBefore": report["statusCountsBefore"],
        "statusCountsAfter": report["statusCountsAfter"],
        "baselineBuilderPassed": report["baselineBuild"]["exitCode"] == 0,
        "updatedBuilderPassed": report.get("updatedBuild", {}).get("exitCode") == 0,
        "allOtherActionsPreserved": report.get("objectPreservation"),
        "actualIndexPreservation": report.get("actualIndexPreservation"),
        "frozenNodePositionsAndArrowGeometryPreserved":
            report.get("frozenNodePositionsAndArrowGeometryPreserved"),
        "headerPolicyPreserved": report["baselineBuild"]["headerPolicyPreserved"],
        "noRemoteOperations": True,
        "noGitRefOrCommitMutation": True,
        "artifactDirectory": str(output),
    }
    print("INTEGRATION_PRESERVATION_SUMMARY " +
          json.dumps(compact, ensure_ascii=False, separators=(",", ":")))
    print("INTEGRATION_CHANGED_FILES " +
          json.dumps(report["changedFiles"], ensure_ascii=False, separators=(",", ":")))
    for index, record in enumerate(report["changedFiles"]):
        if "transferPatch" in record:
            raw = (output / record["transferPatch"]["path"]).read_bytes()
            require(sha256(raw) == record["transferPatch"]["sha256"],
                    "Transfer artifact changed before stdout delivery")
            encoded = base64.b64encode(raw).decode("ascii")
            print("INTEGRATION_PATCH_BASE64 " + str(index) + " " + encoded)
        else:
            raw = (output / record["artifactPath"]).read_bytes()
            require(blob_sha(raw) == record["after"]["git_blob_sha1"],
                    "Changed-file artifact changed before stdout delivery")
            encoded = base64.b64encode(raw).decode("ascii")
            print("INTEGRATION_FILE_BASE64 " + str(index) + " " + encoded)
    print("INTEGRATION_PAYLOADS_COMPLETE " + str(len(report["changedFiles"])) + " " +
          sha256((output / "preservation-report.json").read_bytes()))


def parse_arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, default=Path("."))
    parser.add_argument("--main-commit", required=True,
                        help="Exact current refs/heads/main SHA, fetched by the caller")
    parser.add_argument("--output-dir", type=Path, required=True,
                        help="Artifact directory outside the checkout")
    parser.add_argument("--apply", action="store_true",
                        help="Prepare the accepted target-only file change in this ephemeral checkout")
    parser.add_argument("--acceptance",
                        help="Repository-relative published acceptance JSON")
    parser.add_argument("--acceptance-commit",
                        help="Immutable commit containing acceptance JSON and every cited review/evidence file")
    return parser.parse_args()


def main():
    args = parse_arguments()
    root = args.repository.resolve()
    output = args.output_dir.resolve()
    require(root.is_dir(), "Repository directory is absent")
    require(not output.is_relative_to(root), "Artifact directory must be outside the checkout")
    output.mkdir(parents=True, exist_ok=True)
    require(bool(args.acceptance) == bool(args.acceptance_commit),
            "--acceptance and --acceptance-commit must be supplied together")
    require(not args.apply or args.acceptance,
            "--apply requires published accepted-evidence/review input")
    snapshots = {
        name: safe_path(root, name).read_bytes() if safe_path(root, name).is_file() else None
        for name in MUTABLE
    }
    success = False
    report = {
        "schema": "jain-bfe9-hosted-target-preservation-v1",
        "action": ACTION, "applied": False, "proofCommit": PROOF_COMMIT,
        "proofTree": PROOF_TREE, "mainCommit": args.main_commit,
        "programSha256": sha256(Path(__file__).read_bytes()),
        "noRemoteOperations": True, "noGitRefOrCommitMutation": True,
        "compilerWasNotRerunByThisProgram": True,
    }
    try:
        main_tree_sha = git_commit(root, args.main_commit)
        require(git_commit(root, PROOF_COMMIT) == PROOF_TREE, "Accepted proof tree mismatch")
        report["mainTree"] = main_tree_sha
        main_tree = git_tree(root, args.main_commit)
        proof_tree = git_tree(root, PROOF_COMMIT)
        baseline, manuscripts = verify_baseline(root, args.main_commit, main_tree)
        data = json.loads(baseline[MILESTONES])
        catalogue = json.loads(baseline[CATALOGUE])
        audit = json.loads(baseline[SOURCE_AUDIT])
        original = check_original_contract(data, catalogue, audit)
        report["sourcePreservation"] = verify_sources(root, main_tree, proof_tree)
        report["manuscriptsPreserved"] = manuscripts
        report["qualifiedFrozenBaseline"] = {
            name: sha256(raw) for name, raw in baseline.items() if name in PROTECTED
        }
        report["originalTargetSha256"] = exact_object_digest(original)
        checks = inspect_required_heads(root)
        report["requiredPublicHeads"] = len(checks) - 1
        report["sourceChecks"] = checks
        report["transferPatchSelfTests"] = transfer_self_test()
        acceptance = None
        if args.acceptance:
            acceptance = verify_acceptance(root, args.acceptance, args.acceptance_commit)
            report["acceptanceInput"] = acceptance["acceptanceInput"]
        (output / "acceptance-input.pending.json").write_bytes(json_bytes(pending_template()))
        protected = {name: baseline[name] for name in PROTECTED}
        template = baseline["blueprint/template.html"]
        report["baselineBuild"] = run_builder(root, output, "baseline", data, template, protected)
        baseline_svg = read_file(root, "blueprint/dependency_graph.svg")
        baseline_rendered = index_payload(read_file(root, "blueprint/index.html"))
        report["statusCountsBefore"] = dict(collections.Counter(n["status"] for n in data["nodes"]))
        report["activeNodeCount"] = len(data["nodes"])
        report["activeEdgeCount"] = sum(len(n["needs"]) for n in data["nodes"])
        if args.apply:
            new_data, new_cat, new_audit, history, target = prepare_update(
                root, data, catalogue, audit, acceptance, args.main_commit,
                main_tree_sha, checks)
            sys.dont_write_bytecode = True
            builder = runpy.run_path(str(root / "blueprint/build.py"))
            builder["validate_action_inputs"](copy.deepcopy(new_data))
            require(builder["reviewed_action_digest"](target) == action_digest(target),
                    "Source-audit digest disagrees with pinned builder")
            report["objectPreservation"] = verify_only_target_objects(
                data, new_data, catalogue, new_cat, audit, new_audit)
            for name, value in (
                (MILESTONES, new_data), (CATALOGUE, new_cat),
                (SOURCE_AUDIT, new_audit), (HISTORY, history),
            ):
                write_file(root, name, json_bytes(value))
            report["updatedBuild"] = run_builder(
                root, output, "updated", new_data, template, protected)
            require(svg_geometry(baseline_svg) ==
                    svg_geometry(read_file(root, "blueprint/dependency_graph.svg")),
                    "A frozen node position or arrow geometry changed")
            report["actualIndexPreservation"] = verify_rendered_peer_nodes(
                baseline_rendered, index_payload(read_file(root, "blueprint/index.html")))
            report["sourcePreservationAfter"] = verify_sources(root, main_tree, proof_tree)
            for name, entry in manuscripts.items():
                require(sha256(read_file(root, name)) == entry["sha256"],
                        "Manuscript changed during preparation")
            # Reparse on-disk files after the actual build; do not rely only on in-memory values.
            require(json.loads(read_file(root, MILESTONES)) == new_data, "Builder rewrote node data")
            require(json.loads(read_file(root, CATALOGUE)) == new_cat, "Builder rewrote catalogue")
            require(json.loads(read_file(root, SOURCE_AUDIT)) == new_audit, "Builder rewrote source audit")
            report["frozenNodePositionsAndArrowGeometryPreserved"] = True
            report["statusCountsAfter"] = dict(collections.Counter(n["status"] for n in new_data["nodes"]))
            report["applied"] = True
            report["conditionalOn"] = target["conditionalOn"]
            report["changedFiles"] = emit_files(root, output, baseline, args.main_commit)
            report["publishedAcceptanceFilesRechecked"] = verify_acceptance(
                root, args.acceptance, args.acceptance_commit)["acceptanceInput"]
            (output / "changed-files.json").write_bytes(json_bytes(report["changedFiles"]))
        else:
            report["statusCountsAfter"] = report["statusCountsBefore"]
            report["changedFiles"] = []
            report["statusChangePrepared"] = False
            report["acceptanceRequiredBeforeApply"] = True
        report["passed"] = True
        (output / "preservation-report.json").write_bytes(json_bytes(report))
        emit_delivery_stdout(root, output, report)
        success = True
    except Exception as error:
        success = False
        report["passed"] = False
        report["applied"] = False
        report["failure"] = str(error)
        report["traceback"] = traceback.format_exc()
        (output / "failure-report.json").write_bytes(json_bytes(report))
        raise
    finally:
        if not (success and args.apply):
            for name, content in snapshots.items():
                path = safe_path(root, name)
                if content is None:
                    if path.exists():
                        path.unlink()
                else:
                    write_file(root, name, content)


if __name__ == "__main__":
    main()
