#!/usr/bin/env python3
"""Publish the independently accepted original disc preglue closeness action.

This program does not accept a proof, invoke Lean, fetch Git objects, commit,
or publish remotely. It consumes a separately reviewed acceptance record and
the exact complete hosted verifier report named by that record. There is no
fixture, acceptance override, or partial-evidence promotion mode.

The normal blueprint builder is the only renderer used. An explicit latest-main
metadata commit and unchanged tested source closure are checked before mutation;
peer records, source fingerprints, frozen geometry and header policy are checked
after rendering. --check-only performs the same acceptance/source preflight and
constructs the exact metadata update in memory, without changing any file.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET


ACTION = "collar-coverage--disc-slice-preglue-closeness"
KEY = "discPreglueCloseness4b50"
PREFIX = "JainFirst.Unconditional.DiscCollarPreglueCloseness"
AUDIT = PREFIX + ".Audit4b50"
ORIGINAL = "24b2e11a0c08ea9debfd78b0672c13fa8914b176886b07d258b1ff2c860de23c"
NEEDS = ["collar-coverage--disc-native-convergence", "face-pregluing", "height-mixed-decay"]
ACCEPTANCE_SCHEMA = "jain-disc-preglue-closeness-contract-acceptance-4b50/v1"
VERIFICATION_SCHEMA = "jain-disc-preglue-closeness-hosted-verification-v1"
BUILDER_SHA256 = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
GENERIC_SHA256 = "ef2f81dc2a6c4e8ab7ef4466458fd73697ac960faedee96152e24f87d13a6a5b"
GENERIC_PATH = "tools/lean/disc_physical_equation_publish_1da18.py"
VERIFIER_PATH = "tools/lean/verify_disc_preglue_closeness_4b50.py"
MANIFEST_PATH = "ci/lean/contributions/disc-preglue-closeness-4b50.json"
ORIGINAL_PATH = "docs/validation/disc-preglue-closeness-4b50/original-action.json"
FINAL_HEADS = {
    PREFIX + ".ordinaryWholeSquareClose_of_suppliedReading",
    PREFIX + ".trineWholeSquareClose_of_suppliedReading",
}
META = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/evidence/complete-source-audit.json")
RENDER = ("blueprint/index.html", "blueprint/dependency_graph.svg")
PRESERVE = (
    "AGENTS.md", "blueprint/build.py", "blueprint/organized_layout.py",
    "blueprint/template.html", "blueprint/archive_template.html",
    "blueprint/frozen.json", "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json", "blueprint/layout_areas.json",
    "blueprint/archived.html", "blueprint/bundled.html", "blueprint/archived.json",
    "blueprint/math-references.json", "blueprint/atomic/manifest.json",
    "blueprint/atomic/coverage.json", "blueprint/atomic/decisions.json",
    "blueprint/atomic/before-milestones.json", "blueprint/atomic/before-math-references.json",
)
BUILDER_OUTPUTS = RENDER + ("blueprint/archived.html", "blueprint/bundled.html")
HASH = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
SVG = "http://www.w3.org/2000/svg"
XLINK = "http://www.w3.org/1999/xlink"


def load_module(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ValueError("Cannot load inspected helper: " + str(path))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# Reuse only generic JSON/file/XML primitives. Do not change the peer module's
# ACTION, inventories, acceptance rules, or any other constant, even at runtime.
_generic_path = Path(__file__).with_name("disc_physical_equation_publish_1da18.py")
if hashlib.sha256(_generic_path.read_bytes()).hexdigest() != GENERIC_SHA256:
    raise ValueError("Generic token-span helper changed; review before reuse")
_generic = load_module(_generic_path, "disc_preglue_generic_json_4b50")
require = _generic.require
sha = _generic.sha
decode = _generic.decode
relative = _generic.relative
checked_file = _generic.checked_file
action_digest = _generic.action_digest
replace_value = _generic.replace_value
append_member = _generic.append_member
raw_value = _generic.raw_value
child_values = _generic.child_values
html_data = _generic.html_data
svg_inventory = _generic.svg_inventory


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(
        ["git", *args], cwd=repo, env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
        stderr=subprocess.PIPE, timeout=60)


class GitBlobs:
    """Read exact existing Git objects without one process per source or fetching."""

    def __init__(self, repo: Path):
        self.process = subprocess.Popen(
            ["git", "cat-file", "--batch"], cwd=repo, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})

    def __enter__(self):
        return self

    def __exit__(self, exc_type, *_):
        if exc_type is not None:
            self.process.terminate()
        if self.process.stdin is not None:
            self.process.stdin.close()
        self.process.wait(timeout=30)
        for stream in (self.process.stdout, self.process.stderr):
            if stream is not None:
                stream.close()

    def read(self, commit: str, name: str) -> bytes:
        require(COMMIT.fullmatch(commit) is not None, "Expected exact Git commit")
        relative(name)
        require("\n" not in name and "\r" not in name, "Invalid Git object path")
        self.process.stdin.write((commit + ":" + name + "\n").encode())
        self.process.stdin.flush()
        header = self.process.stdout.readline(4096).strip().split()
        require(len(header) == 3 and header[1] == b"blob", "Missing Git source: " + commit + ":" + name)
        size = int(header[2])
        require(0 <= size <= 128 * 1024**2, "Unexpected Git blob size: " + name)
        raw = self.process.stdout.read(size)
        require(len(raw) == size and self.process.stdout.read(1) == b"\n", "Truncated Git blob: " + name)
        return raw


def canonical_sha(value) -> str:
    return sha(json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode())


def hash_map(value, label):
    require(isinstance(value, dict) and value, "Missing " + label)
    require(all(isinstance(k, str) and isinstance(v, str) and HASH.fullmatch(v)
                for k, v in value.items()), "Malformed " + label)
    return value


def evidence_reference(repo: Path, value, label):
    require(isinstance(value, dict) and isinstance(value.get("path"), str), "Missing " + label)
    return checked_file(repo, value["path"], value["sha256"])


def validate_acceptance(repo: Path, args, blobs: GitBlobs):
    raw = checked_file(repo, args.acceptance, args.acceptance_sha256)
    accepted = decode(raw)
    require(accepted["schema"] == ACCEPTANCE_SCHEMA and accepted["result"] == "accepted"
            and accepted["action"] == ACTION, "Missing independent acceptance of this original action")
    require(accepted["original_action_sha256"] == ORIGINAL and accepted["original_needs"] == NEEDS,
            "Accepted original action or prerequisites differ")
    require(accepted["independent_mathematical_review_complete"] is True
            and accepted["independent_evidence_review_complete"] is True,
            "Independent mathematical and evidence reviews must both be complete")
    require(isinstance(accepted.get("rationale"), str) and accepted["rationale"].strip()
            and accepted.get("limits"), "Acceptance needs a mathematical rationale and explicit limits")
    require(accepted["compatibility_base_commit"] == args.base_commit,
            "Publication base has not received this acceptance's compatibility review")
    source_commit, proof_head = accepted["source_commit"], accepted["proof_head"]
    require(all(isinstance(x, str) and COMMIT.fullmatch(x)
                for x in (source_commit, proof_head, args.base_commit)), "Expected exact source/base commits")
    evidence_reference(repo, accepted["source_review"], "independent source review")
    verification = decode(evidence_reference(repo, accepted["verification"], "hosted verification"))
    require(verification["schema"] == VERIFICATION_SCHEMA and verification["action"] == ACTION
            and verification["status"] == "complete-hosted-scoped-evidence"
            and verification["complete"] is True and verification["proof_acceptance"] is False,
            "Complete compiler evidence and separate mathematical acceptance are required")
    for field in ("scoped_strict_compiler_evidence_complete", "exact_owned_audit_bundle",
                  "producer_inherited_inputs_stable", "integration_parents_independently_checked",
                  "verification_inputs_stable"):
        require(verification[field] is True, "Incomplete verifier gate: " + field)
    require(not verification["missing_coverage"] and not verification["rejected_candidates"]
            and not verification["recorded_nonpasses"], "The accepted hosted run contains missing or rejected roots")
    require(verification["borrowed_binaries_locally_rehashed"] is False
            and verification["transitive_provenance_review_required"] is True,
            "The original hosted provenance boundary must remain explicit")
    authentication, producer = verification["authentication"], verification["producer"]
    require(authentication["run_status"] == "completed" and authentication["run_conclusion"] == "success"
            and authentication["source_commit"] == source_commit
            and producer["GITHUB_SHA"] == source_commit and producer["PR_HEAD_SHA"] == proof_head,
            "Accepted run, source integration or proof head differs")
    require(git(repo, "show", "-s", "--format=%P", source_commit).decode().split() ==
            [producer["CHECKED_BASE_SHA"], proof_head], "Actual tested integration parents differ")

    # The verifier's current source scanner is reused only after binding its
    # complete bytes to the actual checked integration. Importing it runs no Lean.
    verifier_bytes = blobs.read(source_commit, VERIFIER_PATH)
    checked_file(repo, VERIFIER_PATH, sha(verifier_bytes))
    verifier_module = load_module(repo / VERIFIER_PATH, "disc_preglue_source_inventory_4b50")
    scanner = verifier_module.Verifier(repo, [])
    inventory = scanner.check_inventory()
    require(verification["inventory"]["original_action_contract_unchanged"] is True
            and verification["inventory"]["original_prerequisite_records_unchanged"] is True,
            "Verifier original-contract checks are incomplete")
    spec = decode((repo / MANIFEST_PATH).read_bytes())
    roots, audit_roots = spec["roots"], spec["audits"]
    require(spec["action"] == ACTION and audit_roots == [AUDIT], "Contribution identity differs")
    owned = set(roots) | set(audit_roots)
    require(len(owned) == len(roots) + len(audit_roots), "Duplicate owned contribution root")
    sources = hash_map(accepted["source_sha256"], "accepted owned sources")
    require(set(sources) == {m.replace(".", "/") + ".lean" for m in owned},
            "Acceptance does not name exactly the manifest's owned source files")
    records = verification["selected_fresh_receipts"]
    require(set(records) == owned, "Fresh receipt inventory differs from the accepted contribution")
    for module in sorted(owned):
        path = module.replace(".", "/") + ".lean"
        record = records[module]
        checked_file(repo, path, sources[path])
        require(sha(blobs.read(source_commit, path)) == sources[path]
                and sha(blobs.read(proof_head, path)) == sources[path],
                "Owned source differs from the checked integration or proof head: " + path)
        require(record["module"] == module and record["status"] == "passed"
                and record["exit_code"] == 0 and record["inputs_stable"] is True
                and record["source_sha256"] == sources[path], "Fresh source-bound receipt differs: " + module)
        expected_outputs = {"strict/" + module.replace(".", "/") + ext for ext in verifier_module.SUFFIXES}
        require(set(hash_map(record["outputs_sha256"], "owned output bundle")) == expected_outputs,
                "Fresh output companion inventory differs: " + module)
    require(verification["covered_implementation_roots"] == len(roots)
            and verification["inventory"]["implementation_source_sha256"] ==
            {m: sources[m.replace(".", "/") + ".lean"] for m in roots},
            "Verifier implementation/source inventory differs")
    audit = verification["audit"]
    require(accepted["audit_summary"] == audit["summary"], "Accepted actual audit totals differ")
    summary, origins = audit["summary"], audit["actual_origin_summaries"]
    require(set(origins) == set(roots) and summary["origins"] == len(roots)
            and summary["declarations"] == sum(r["declarations"] for r in origins.values())
            and summary["private"] == sum(r["private"] for r in origins.values()),
            "Actual-origin totals are inconsistent")
    require(set(summary["distinct_axioms"]) <= verifier_module.ALLOWED_AXIOMS,
            "Unexpected recursive proof axiom")
    require(audit["reviewed_audit_source_sha256"] == sources[AUDIT.replace(".", "/") + ".lean"] ==
            inventory["reviewed_audit_sha256"], "Reviewed exhaustive audit source differs")
    public = audit["required_public_types"]
    type_hashes = hash_map(accepted["public_type_sha256"], "accepted complete public types")
    require(set(public) == set(type_hashes) == set(verifier_module.REQUIRED)
            and FINAL_HEADS <= set(public) and summary["required_public"] == len(public),
            "Complete accepted public theorem inventory differs")
    for name, row in public.items():
        require(row["type_sha256"] == type_hashes[name]
                and (row["module"], row["kind"]) == verifier_module.REQUIRED[name]
                and row["kind"] == "theorem", "Accepted full type/origin differs: " + name)
    definitions = audit["original_definition_dumps"]
    require(set(definitions) == set(accepted["original_definition_dumps"]) == verifier_module.DEFINITIONS,
            "Original reading/preglue definition inventory differs")
    for name, row in definitions.items():
        expected = {key: row[key] for key in ("type_sha256", "body_sha256")}
        require(accepted["original_definition_dumps"][name] == expected,
                "Accepted original definition type/body differs: " + name)

    controls = {**verifier_module.COMMON_HASHES, **verifier_module.HOSTED_HASHES,
                MANIFEST_PATH: inventory["manifest_sha256"],
                ORIGINAL_PATH: inventory["original_contract_sha256"],
                GENERIC_PATH: GENERIC_SHA256, VERIFIER_PATH: sha(verifier_bytes)}
    for path, digest in controls.items():
        checked_file(repo, path, digest)
        require(sha(blobs.read(source_commit, path)) == digest, "Checked control differs: " + path)
    require(verification["inventory"]["common_checker_and_configuration_sha256"] ==
            verifier_module.COMMON_HASHES, "Recorded common checker/configuration differs")
    # This is a source comparison, not a reconstruction of omitted cache binaries.
    closure = scanner.closure(AUDIT)
    for module, digest in closure.items():
        path = module.replace(".", "/") + ".lean"
        require(sha(blobs.read(source_commit, path)) == digest,
                "Current imported project source differs from the tested integration: " + path)
    scanner.check_stability()
    # The scanner also observed milestones while checking the original contract.
    # Its deliberate publication change is guarded below by exact base bytes,
    # three-field target edits, peer comparisons and rendered-contract checks.
    # Keep every proof source and control watched throughout publication.
    scanner.watched.pop(repo / "blueprint/milestones.json")
    return accepted, verification, scanner, controls, {
        "tested_integration": source_commit, "metadata_base_commit": args.base_commit,
        "project_source_closure": closure, "project_source_closure_count": len(closure),
        "project_source_closure_sha256": canonical_sha(closure),
        "controls_sha256": controls, "borrowed_binaries_locally_rehashed": False,
    }


def check_peers(before: str, after: str):
    a, b = decode(before), decode(after)
    require(set(a) == set(b) and len(a["nodes"]) == len(b["nodes"]), "Blueprint inventory changed")
    old_raw, new_raw = child_values(before, ["nodes"]), child_values(after, ["nodes"])
    for i, (old, new) in enumerate(zip(a["nodes"], b["nodes"])):
        require(old["id"] == new["id"], "Node identity/order changed")
        if old["id"] != ACTION:
            require(old_raw[i] == new_raw[i], "Peer node bytes changed: " + old["id"])
    for key in set(a) - {"nodes"}:
        require(raw_value(before, [key]) == raw_value(after, [key]), "Peer metadata bytes changed: " + key)


def eligible(nodes):
    return {key for key, n in nodes.items() if n["status"] == "open"
            and all(nodes[d]["status"] == "proved" for d in n["needs"])}


def source_checks(repo: Path, accepted, verification, scanner):
    checks = []
    for name, row in sorted(verification["audit"]["required_public_types"].items()):
        path = row["module"].replace(".", "/") + ".lean"
        short = name.rsplit(".", 1)[1]
        clean_lines = scanner.source(row["module"])["clean"].splitlines()
        matches = [i + 1 for i, line in enumerate(clean_lines)
                   if re.search(r"^\s*(?:(?:public|protected|noncomputable)\s+)*(?:theorem|lemma)\s+"
                                + re.escape(short) + r"\b", line)]
        require(len(matches) == 1, "Accepted theorem source location is not unique: " + name)
        hypotheses = (
            "Every supplied original StripDiscReading for the original full fibre, native sequence, "
            "marked disc and energy 2π is retained. The complete compactified-map distance uses "
            "reading.node n - node and that same reading.scale_pos n. All ordinary stages include ∅; "
            "the original trine range is 0 < εL < π. No geometric premise is added to the paper application."
            if name in FINAL_HEADS else
            "Supporting theorem with exactly the hypotheses of its accepted complete public type. "
            "The independently reviewed proof chain derives original energy capture, neck/tail "
            "control and complete-square comparison for the same supplied reading; consult the "
            "bound full type and original-contract review for this declaration's precise scope.")
        checks.append({"path": path, "declaration": name, "line": matches[0],
                       "role": "proof", "materialHypotheses": hypotheses,
                       "sourceSha256": accepted["source_sha256"][path],
                       "completeTypeSha256": accepted["public_type_sha256"][name]})
    path = AUDIT.replace(".", "/") + ".lean"
    line = next(i + 1 for i, text in enumerate((repo / path).read_text().splitlines()) if text == "run_cmd do")
    checks.append({"path": path, "declaration": "run_cmd", "line": line, "role": "audit",
                   "sourceSha256": accepted["source_sha256"][path],
                   "materialHypotheses": "Exhaustive actual-origin enumeration includes private/generated declarations; "
                   "complete required public types and six original definition bodies are retained. Actual totals "
                   "and recursive-axiom evidence are bound to the separately accepted original hosted packet."})
    return checks


def prepare_metadata(repo: Path, before, accepted, verification, args, scanner):
    milestone, catalogue, audit = [decode(before[name]) for name in META]
    nodes = {n["id"]: n for n in milestone["nodes"]}
    require(len(nodes) == len(milestone["nodes"]), "Duplicate active node")
    original = nodes[ACTION]
    require(original["status"] == "open" and action_digest(original) == ORIGINAL
            and original["needs"] == NEEDS and not original.get("conditionalOn"),
            "Original target changed or is already promoted")
    snapshot = decode((repo / ORIGINAL_PATH).read_bytes())
    old_nodes = {n["id"]: n for n in snapshot["nodes"]}
    for name in [ACTION, *NEEDS]:
        require(nodes[name] == old_nodes[name]
                and next(n for n in catalogue["nodes"] if n["id"] == name) == old_nodes[name],
                "Original target/prerequisite record changed: " + name)
    require(all(nodes[n]["status"] == "proved" for n in NEEDS), "An original prerequisite remains unfinished")
    counts = dict(Counter(n["status"] for n in nodes.values()))
    require(audit["statusCounts"] == counts and audit["activeNodeCount"] == len(nodes)
            and audit["activeEdgeCount"] == sum(len(n["needs"]) for n in nodes.values()),
            "Current source-audit aggregate differs")
    target = copy.deepcopy(original)
    target["status"] = "proved"
    target["files"] += [p for p in sorted(accepted["source_sha256"]) if p not in target["files"]]
    summary = accepted["audit_summary"]
    target["evidence"] = (
        "Formalized by ordinaryWholeSquareClose_of_suppliedReading and trineWholeSquareClose_of_suppliedReading "
        "for every supplied original strip-level reading, all ordinary stages including ∅ and the original local-S "
        "datum in 0 < εL < π. The original full fibre, marked disc, native sequence, fixed node and the same "
        "reading's nodes/scales are retained. Original energy accounting derives core capture, insertion-neck "
        "and both infinite-tail control; the supremum distance on the entire compactified square tends to zero. "
        "This includes separately supplied normalized readings without constructing a new reading or subsequence. "
        f"All {len(accepted['source_sha256'])} owned roots passed fresh strict warning-as-error checks. "
        f"The exhaustive {summary['origins']}-origin audit covers {summary['declarations']} declarations, "
        f"including {summary['private']} private declarations and {summary['required_public']} complete required "
        "public theorem types, with only propext, Classical.choice and Quot.sound recursively. Six original "
        "definition dumps preserve selected-data identity. Independent original-contract and complete-evidence "
        "reviews passed. No collar, normalization, inverse or correction-family construction is asserted. "
        "Accepted evidence: " + args.acceptance + "; compiler verification: " + accepted["verification"]["path"] +
        "; independent review: " + accepted["source_review"]["path"] + ".")
    require({k: v for k, v in target.items() if k not in {"status", "files", "evidence"}} ==
            {k: v for k, v in original.items() if k not in {"status", "files", "evidence"}},
            "Target mathematical contract changed")
    updated_nodes = {**nodes, ACTION: target}
    require(eligible(nodes) - eligible(updated_nodes) == {ACTION}
            and not (eligible(updated_nodes) - eligible(nodes)),
            "A peer's readiness styling would change; obtain a new scoped rendering review")
    texts = {name: before[name].decode() for name in META}
    for name in META[:2]:
        doc = decode(texts[name]); idx = next(i for i, n in enumerate(doc["nodes"]) if n["id"] == ACTION)
        for field in ("status", "files", "evidence"):
            texts[name] = replace_value(texts[name], ["nodes", idx, field], target[field])
        check_peers(before[name].decode(), texts[name])
        for field in set(original) - {"status", "files", "evidence"}:
            require(raw_value(before[name].decode(), ["nodes", idx, field]) ==
                    raw_value(texts[name], ["nodes", idx, field]),
                    "Original target contract field bytes changed: " + field)
    review = copy.deepcopy(audit["activeContracts"][ACTION])
    require(review["nodeSha256"] == ORIGINAL and KEY not in review["reviewBasis"] and KEY not in audit,
            "Target review is stale or already contains this contribution")
    review["nodeSha256"] = action_digest(target)
    review["reviewBasis"].append(KEY)
    for check in review["sourceChecks"]:
        if check["declaration"] == "exists_neck_control":
            check["materialHypotheses"] = (
                "Supporting control of the explicit published preglue. The same native sequence's "
                "global comparison is proved by the accepted supplied-reading theorems below.")
    review["sourceChecks"].extend(source_checks(repo, accepted, verification, scanner))
    texts[META[2]] = replace_value(texts[META[2]], ["activeContracts", ACTION], review)
    for path, digest in sorted(accepted["source_sha256"].items()):
        previous = audit["sourceSha256"].get(path)
        require(previous is None or previous == digest, "Existing reviewed source fingerprint conflicts: " + path)
        if previous is None:
            texts[META[2]] = append_member(texts[META[2]], ["sourceSha256"], path, digest)
    after_counts = dict(Counter(n["status"] for n in updated_nodes.values()))
    texts[META[2]] = replace_value(texts[META[2]], ["statusCounts"], after_counts)
    record = {
        "actions": [ACTION], "statusChanges": {ACTION: "open -> proved"},
        "proofSourceCommit": accepted["proof_head"], "checkedSourceCommit": accepted["source_commit"],
        "metadataBaseCommit": args.base_commit, "producer": verification["producer"],
        "artifactAuthentication": verification["authentication"],
        "acceptance": args.acceptance, "acceptanceSha256": args.acceptance_sha256,
        "verification": accepted["verification"], "sourceReview": accepted["source_review"],
        "sourceSha256": accepted["source_sha256"], "completePublicTypeSha256": accepted["public_type_sha256"],
        "originalDefinitionDumps": accepted["original_definition_dumps"], "auditTotals": summary,
        "freshRoots": len(accepted["source_sha256"]), "statusCountsBefore": counts,
        "statusCountsAfter": after_counts, "addedActions": [], "retiredActions": [],
        "arrowsAdded": 0, "arrowsRemoved": 0, "originalStatementAssumptionsAndNeedsPreserved": True,
        "sameRetainedWitnesses": True, "borrowedBinariesLocallyRehashed": False,
        "scope": "The original full-square disc preglue closeness action only. The same supplied reading "
        "and native sequence are retained. Normalization, original weighted coordinates, inverses, corrections "
        "and collars keep their separate action statuses. The archived full-configuration adapter is uncompiled research.",
    }
    texts[META[2]] = append_member(texts[META[2]], [], KEY, record)
    old_text, new_text = before[META[2]].decode(), texts[META[2]]
    updated_audit = decode(new_text)
    require(set(updated_audit) == set(audit) | {KEY}, "Unexpected source-audit fields")
    for field in set(audit) - {"activeContracts", "sourceSha256", "statusCounts"}:
        require(raw_value(old_text, [field]) == raw_value(new_text, [field]), "Peer audit field bytes changed: " + field)
    for field in ("activeContracts", "sourceSha256"):
        old_raw, new_raw = child_values(old_text, [field]), child_values(new_text, [field])
        if field == "activeContracts":
            require(set(old_raw) == set(new_raw), "Active review inventory changed")
        else:
            require(set(new_raw) == set(old_raw) | set(accepted["source_sha256"]), "Unexpected source fingerprints")
        for name, raw in old_raw.items():
            if not (field == "activeContracts" and name == ACTION):
                require(new_raw[name] == raw, "Peer review/fingerprint bytes changed: " + name)
    return texts, target, counts, after_counts


def check_svg(before: bytes, after: bytes, target):
    a, old, old_edges = svg_inventory(before)
    b, new, new_edges = svg_inventory(after)
    require(old.keys() == new.keys() and old_edges.keys() == new_edges.keys(), "Rendered topology changed")
    for key in old_edges:
        require(ET.tostring(old_edges[key]) == ET.tostring(new_edges[key]), "Rendered arrow changed: " + key)
    key = "node-" + ACTION
    for name in old:
        if name != key:
            require(ET.tostring(old[name]) == ET.tostring(new[name]), "Peer SVG node/style changed: " + name)
    for group, readiness, status, fill, stroke, width in (
        (old[key], "true", "Open", "#ffffff", "#263341", "3"),
        (new[key], "false", "Formalized", "#c8e9ae", "#60953b", "1"),
    ):
        require(group.get("data-inputs-formalized") == readiness, "Unexpected target eligibility flag")
        group.attrib.pop("data-inputs-formalized")
        shapes, links = 0, 0
        tooltip = target["title"] + " — " + status + " · " + target["paperLabel"]
        if readiness == "true":
            tooltip += " · All inputs Formalized"
        for element in group.iter():
            if element.tag in {"{" + SVG + "}" + t for t in ("ellipse", "polygon", "path")}:
                require({k: element.get(k) for k in ("fill", "stroke", "stroke-width")} ==
                        {"fill": fill, "stroke": stroke, "stroke-width": width}, "Unexpected target status styling")
                for attr in ("fill", "stroke", "stroke-width"):
                    element.attrib.pop(attr)
                shapes += 1
            elif element.tag == "{" + SVG + "}a":
                require(element.get("{" + XLINK + "}title") == tooltip, "Unexpected target tooltip")
                element.attrib.pop("{" + XLINK + "}title")
                links += 1
        require(shapes > 0 and links > 0, "Target SVG structure missing")
    require(ET.tostring(a) == ET.tostring(b), "Frozen geometry, areas or unrelated SVG changed")


def header(raw: bytes) -> str:
    matches = re.findall(r"<header(?:\s[^>]*)?>.*?</header>", raw.decode(), re.S)
    require(len(matches) == 1, "Expected exactly one rendered header")
    return matches[0]


def expected_header(template: bytes, data) -> str:
    counts = Counter(n["status"] for n in data["nodes"])
    legend = "\n".join(
        f'    <span><i class="key {status}"></i>{label} ({counts[status]})</span>'
        for status, label in (("proved", "Formalized"), ("partial", "Partial"),
                              ("open", "Open"), ("conditional", "Conditional")) if counts[status])
    ready = len(eligible({n["id"]: n for n in data["nodes"]}))
    if ready:
        legend += ('\n    <span><i class="key inputs-formalized"></i>'
                   f'Open with formalized inputs ({ready})</span>')
    value = header(template)
    require(value.count("<!--BLUEPRINT_LEGEND-->") == 1, "Header template changed")
    return value.replace("<!--BLUEPRINT_LEGEND-->", legend)


def check_render(repo: Path, before, texts, target):
    old = html_data(before[RENDER[0]])
    new_raw = (repo / RENDER[0]).read_bytes()
    new = html_data(new_raw)
    old_target = next(n for n in old["nodes"] if n["id"] == ACTION)
    new_target = next(n for n in new["nodes"] if n["id"] == ACTION)
    for field in ("mathReferences", "mathContext", "mathReferenceNote"):
        require(old_target.get(field) == new_target.get(field), "Target mathematical reference changed: " + field)
    expected_sources = [{"path": path, "sha256": sha((repo / path).read_bytes())} for path in target["files"]]
    require(new_target["sources"] == expected_sources, "Rendered accepted source inventory differs")
    require(new["meta"]["source_digest"] == sha(texts[META[0]].encode()), "Rendered metadata digest differs")
    for data, expected in ((old, decode(before[META[0]])["nodes"]), (new, decode(texts[META[0]])["nodes"])):
        actual = next(n for n in data["nodes"] if n["id"] == ACTION)
        original = next(n for n in expected if n["id"] == ACTION)
        require({k: v for k, v in actual.items() if k not in
                 {"sources", "mathReferences", "mathContext", "mathReferenceNote"}} == original,
                "Rendered target differs from the exact metadata")
        data["nodes"] = [n for n in data["nodes"] if n["id"] != ACTION]
        for field in ("generated", "source_digest"):
            data["meta"].pop(field, None)
    require(old == new, "Non-target rendered payload or page metadata changed")
    template = before["blueprint/template.html"]
    require(header(before[RENDER[0]]) == expected_header(template, decode(before[META[0]]))
            and header(new_raw) == expected_header(template, decode(texts[META[0]])),
            "Header differs beyond the expected computed legend")
    new_svg = (repo / RENDER[1]).read_bytes()
    require(new_svg.strip() in new_raw, "Rendered page and standalone SVG differ")
    check_svg(before[RENDER[1]], new_svg, target)


def publish(args):
    repo = args.repo.resolve()
    require(COMMIT.fullmatch(args.base_commit) and HASH.fullmatch(args.acceptance_sha256),
            "Exact metadata base and acceptance SHA256 are required")
    destination = repo / relative(args.report)
    require(destination.resolve().is_relative_to(repo) and not destination.exists(), "Report path exists or escapes repository")
    with GitBlobs(repo) as blobs:
        accepted, verification, scanner, controls, compatibility = validate_acceptance(repo, args, blobs)
        before = {}
        for path in META + RENDER + PRESERVE:
            raw = blobs.read(args.base_commit, path)
            before[path] = checked_file(repo, path, sha(raw))
        require(sha(before["blueprint/build.py"]) == BUILDER_SHA256, "Reviewed normal blueprint builder changed")
        texts, target, counts, after_counts = prepare_metadata(repo, before, accepted, verification, args, scanner)
        if args.check_only:
            scanner.check_stability()
            print(json.dumps({"status": "accepted-evidence-preflight-only-no-files-changed", "action": ACTION,
                              "before": counts, "after": after_counts,
                              "compatibility_project_sources": compatibility["project_source_closure_count"]}))
            return
        for path, raw in before.items():
            checked_file(repo, path, sha(raw))
        scanner.check_stability()
        try:
            for path, text in texts.items():
                (repo / path).write_text(text)
            built = subprocess.run([sys.executable, "blueprint/build.py"], cwd=repo, capture_output=True,
                                   text=True, timeout=300)
            require(built.returncode == 0, "Normal blueprint build failed:\n" + built.stdout + built.stderr)
            for path in PRESERVE:
                require((repo / path).read_bytes() == before[path], "Preserved blueprint/header/history changed: " + path)
            for path, text in texts.items():
                require((repo / path).read_bytes() == text.encode(), "Prepared metadata changed during rendering: " + path)
            check_render(repo, before, texts, target)
            scanner.check_stability()
            checked_file(repo, args.acceptance, args.acceptance_sha256)
            evidence_reference(repo, accepted["verification"], "accepted verification")
            evidence_reference(repo, accepted["source_review"], "accepted source review")
            for path, digest in controls.items():
                checked_file(repo, path, digest)
            report = {
                "schema": "jain-disc-preglue-closeness-metadata-publication-4b50/v1",
                "result": "target-only-proved-update-verified", "action": ACTION,
                "original_action_sha256": ORIGINAL, "updated_action_sha256": action_digest(target),
                "acceptance": {"path": args.acceptance, "sha256": args.acceptance_sha256},
                "verification": accepted["verification"], "source_review": accepted["source_review"],
                "compatibility": compatibility, "audit_summary": accepted["audit_summary"],
                "publisher_sha256": sha(Path(__file__).read_bytes()), "generic_json_helper_sha256": GENERIC_SHA256,
                "blueprint_builder_sha256": BUILDER_SHA256, "status_counts_before": counts,
                "status_counts_after": after_counts, "peer_records_byte_identical": True,
                "peer_review_and_source_fingerprints_preserved": True, "original_contract_unchanged": True,
                "frozen_geometry_and_all_arrows_preserved": True, "peer_svg_nodes_and_styles_identical": True,
                "target_eligibility_change": {"before": "true", "after": "false"},
                "header_policy_preserved": True, "borrowed_binaries_locally_rehashed": False,
                "files_before_sha256": {p: sha(b) for p, b in before.items()},
                "changed_files_sha256": {p: sha((repo / p).read_bytes()) for p in META + RENDER},
                "build_stdout": built.stdout, "build_stderr": built.stderr,
            }
            require(not destination.exists(), "Publication report destination changed")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_text(json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n")
            print(json.dumps({"result": report["result"], "counts": after_counts, "report": args.report}))
        except BaseException:
            for path in META + BUILDER_OUTPUTS:
                (repo / path).write_bytes(before[path])
            raise


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--acceptance", required=True, help="repository-relative independently accepted contract JSON")
    parser.add_argument("--acceptance-sha256", required=True, help="exact independently reviewed acceptance digest")
    parser.add_argument("--base-commit", required=True, help="exact reviewed latest-main metadata commit, already local")
    parser.add_argument("--report", default="blueprint/evidence/disc-preglue-closeness-4b50/publication.json")
    parser.add_argument("--check-only", action="store_true", help="complete acceptance/source preflight without mutation")
    args = parser.parse_args()
    try:
        publish(args)
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, "Publication refused: " + str(error) + "\n")


if __name__ == "__main__":
    main()
