#!/usr/bin/env python3
"""Independently review prepared publication of the original disc equation action.

This reads an immutable setup commit and its prepared working tree, rehashes the
accepted evidence, and replays the unchanged normal blueprint builder without
writing its outputs. It does not run Lean or grant a new compiler acceptance.
The only file it writes is its explicit publication review report.
"""
from collections import Counter
from contextlib import redirect_stdout
import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import runpy
import subprocess
import sys
from unittest.mock import patch
import xml.etree.ElementTree as ET

SOURCE = "0fd6fcdf8cf404ab1b45fd589e537448ea84df43"
INTEGRATION = "8120a2aab65eb74d79555573b972817d1ce5447e"
BASE = "afc5284228b0c3911280656a87c79dc78b24cc40"
BASE_TREE = "a83bf9a628decdf52f709f122765aca9c9d1d3c9"
PROOF_MERGE = "2463501c08a95b1ba2d8067b14a89b9724250902"
PROOF_MERGE_TREE = "e2c9fe4029ea90e0978586935d5f702169454ca3"
PROOF_MERGE_PARENT = "6027a23af790a24510a5e0bfbfcabf9258b9dd51"
OBSOLETE_SETUP = "c92c87d03c15a28fb2a09603912e38cf18073442"
EVIDENCE = "e454d936940a58ede719c27e2918c3e54f6b5c7d"
EVIDENCE_TREE = "c5ce4b5c27d6bd5d21ba37910af2edcbd484f557"
BOOTSTRAP = "4d714506a02280ddc4781c5985d03ccebde88ad8"
BOOTSTRAP_TREE = "95ff6d3a31a46504acc18f969335404a260f08b2"
ACTION = "face-pregluing--disc-equation-continuity"
OWN = "blueprint/evidence/disc-equation-continuity-31c2/"
PACKET = OWN + "accepted-run13/"
WORKFLOW = ".github/workflows/disc-equation-publication-31c2.yml"
CHECKER = OWN + "checkers/review_equation_publication.py"
PRODUCER = OWN + "publication/apply_metadata.py"
RECEIPT = OWN + "publication/preparation-receipt.json"
REPORT = OWN + "publication/independent-publication-review.json"
KEY = "discEquationContinuityAccepted31c2"
METADATA = {
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
    "blueprint/dependency_graph.svg",
}
ACCEPTANCE_SHA = "c3ad8ab861728bf23ee9bddb0142105e03bb80f1d443b880288c617b547153b3"
PACKET_MANIFEST_SHA = "39366024b121597c3301785a96c9b8eb95c04bfd0d2dd32421bd649d1dba3fb0"
ZIP_SHA = "b92002efd363b2b4f49f6f948eb676e44437685cc1d86307e5ad650eb0eaf850"
ZIP_BLOB = "3f04931d5aa865904fff0f3b975046ca1c2aac2a"
VALIDATOR_SHA = "11eb7a3ff69358952d86595ac035ae3ac80cf70608b6136f82cf712567be915a"
CONTRIBUTION = "ci/lean/contributions/disc-equation-continuity-20261208-31c2.json"
CONTRIBUTION_SHA = "02909b32f1b070612276b84b3f5343c84c301bf3fe9d03d28051bc7ecd80f16a"
sys.dont_write_bytecode = True


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(body):
    return hashlib.sha256(body).hexdigest()


def blob(body):
    return hashlib.sha1(f"blob {len(body)}\0".encode() + body).hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse(body):
    return json.loads(body, object_pairs_hook=unique)


def differences(left, right):
    return {key for key in set(left) | set(right)
            if key not in left or key not in right or left[key] != right[key]}


def safe_relative(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts
            and str(path) == name, "Unsafe path: " + name)


def main(args, report):
    repo = args.repo.resolve()
    require(re.fullmatch(r"[0-9a-f]{40}", args.seed) is not None,
            "The setup seed must be an explicit complete commit SHA")
    require(args.report.resolve() == (repo / REPORT).resolve(),
            "Unexpected review output path")
    require(not args.report.exists(), "Review output already exists")

    def git(*command):
        return subprocess.check_output(
            ["git", "-c", "core.pager=cat", *command], cwd=repo)

    def committed(revision, name):
        safe_relative(name)
        return git("show", revision + ":" + name)

    def tree(revision, prefix=None):
        command = ["ls-tree", "-r", "-z", revision]
        if prefix is not None:
            command += ["--", prefix]
        result = {}
        for record in git(*command).split(b"\0"):
            if not record:
                continue
            metadata, raw_name = record.split(b"\t", 1)
            mode, kind, object_id = metadata.decode().split()
            name = raw_name.decode()
            require(name not in result, "Duplicate Git tree path")
            result[name] = (mode, kind, object_id)
        return result

    def current(name):
        safe_relative(name)
        path = repo / name
        require(path.is_file() and not path.is_symlink(),
                "Missing/nonregular working-tree file: " + name)
        require(path.resolve().is_relative_to(repo), "Path leaves repository")
        return path.read_bytes()

    def js(name, revision=None):
        return parse(current(name) if revision is None
                     else committed(revision, name))

    def parents(revision):
        raw = git("cat-file", "-p", revision).decode()
        return re.findall(r"^parent ([0-9a-f]{40})$", raw, re.M)

    require(git("rev-parse", "HEAD").decode().strip() == args.seed,
            "Working tree does not have the independently supplied setup HEAD")
    require(git("rev-parse", EVIDENCE + "^{tree}").decode().strip() == EVIDENCE_TREE,
            "Accepted evidence tree differs")
    require(git("rev-parse", BOOTSTRAP + "^{tree}").decode().strip() == BOOTSTRAP_TREE,
            "Publication bootstrap tree differs")
    require(parents(args.seed) == [BOOTSTRAP], "Unexpected setup ancestry")
    require(parents(BOOTSTRAP) == [BASE, EVIDENCE, OBSOLETE_SETUP],
            "Unexpected ordered publication bootstrap parents")
    require(git("rev-parse", BASE + "^{tree}").decode().strip() == BASE_TREE,
            "Peer-preserving metadata base tree differs")
    require(git("rev-parse", PROOF_MERGE + "^{tree}").decode().strip() == PROOF_MERGE_TREE
            and parents(PROOF_MERGE) == [PROOF_MERGE_PARENT, SOURCE],
            "Historical source-preserving proof merge identity differs")
    require(parents(EVIDENCE) == [SOURCE], "Evidence is not the accepted source's child")
    seed_tree, base_tree = tree(args.seed), tree(BASE)
    bootstrap_tree, evidence_tree = tree(BOOTSTRAP), tree(EVIDENCE, OWN)
    require(differences(seed_tree, bootstrap_tree) == {CHECKER, PRODUCER, WORKFLOW},
            "Setup changes more than the three reviewed publication tools")
    require(all(name not in bootstrap_tree for name in (CHECKER, PRODUCER, WORKFLOW)),
            "Setup tools must be new files")
    for name, entry in base_tree.items():
        if not name.startswith(OWN):
            require(seed_tree.get(name) == entry,
                    "Setup altered a main source/configuration/history file: " + name)
    require(all(name in base_tree or name.startswith(OWN) or name == WORKFLOW
                for name in seed_tree), "Unrelated path added in publication setup")
    for name, entry in evidence_tree.items():
        require(seed_tree.get(name) == entry,
                "Accepted evidence was changed or omitted: " + name)
        require(blob(current(name)) == entry[2],
                "Accepted evidence working-tree bytes changed: " + name)
    for name in (CHECKER, PRODUCER, WORKFLOW):
        require(current(name) == committed(args.seed, name),
                "Publication tool differs from the immutable seed: " + name)

    require(not git("diff", "--cached", "--name-only"),
            "The reviewer requires an unstaged prepared tree")
    changed = set(git("diff", "--name-only", "-z", args.seed, "--").decode().split("\0")) - {""}
    require(changed == METADATA, "Prepared tracked changes are not exactly the five metadata outputs")
    require(not git("diff", "--summary", args.seed, "--"),
            "Prepared metadata changed file modes, names or membership")
    untracked = set(git("ls-files", "--others", "--exclude-standard", "-z").decode().split("\0")) - {""}
    require(untracked == {RECEIPT}, "Unexpected untracked output before independent review")
    before_status = git("status", "--porcelain=v1", "-z", "--untracked-files=all")
    require((repo / RECEIPT).is_file() and not (repo / RECEIPT).is_symlink(),
            "Preparation receipt must be a new regular file")
    receipt = js(RECEIPT)
    report["preparation_receipt"] = {"path": RECEIPT, "sha256": sha(current(RECEIPT))}

    acceptance_bytes = current(OWN + "acceptance.json")
    require(sha(acceptance_bytes) == ACCEPTANCE_SHA, "Acceptance record changed")
    acceptance = parse(acceptance_bytes)
    require(acceptance["action"]["id"] == ACTION
            and acceptance["execution"]["source_head"] == SOURCE
            and acceptance["execution"]["executed_integration"] == INTEGRATION
            and acceptance["execution"]["run_id"] == 48199369452,
            "Accepted source/run/action identity mismatch")

    referenced_files = []
    def check_references(value):
        if isinstance(value, dict):
            if {"path", "bytes", "sha256"} <= set(value):
                name = OWN + value["path"]
                body = current(name)
                require(len(body) == value["bytes"] and sha(body) == value["sha256"],
                        "An accepted reference changed: " + name)
                referenced_files.append(name)
            for child in value.values():
                check_references(child)
        elif isinstance(value, list):
            for child in value:
                check_references(child)
    check_references(acceptance)
    require(sha(current(OWN + "checkers/validate_evidence.py")) == VALIDATOR_SHA,
            "The accepted fresh evidence validator changed")
    proof_files = {
        module.replace(".", "/") + ".lean": digest
        for module, digest in acceptance["execution"]["source_sha256"].items()
    }
    require(len(proof_files) == 10, "Expected nine implementation sources plus Audit")
    exact_sources = dict(proof_files)
    exact_sources.update(acceptance["execution"]["reviewed_control_sha256"])
    exact_sources[CONTRIBUTION] = CONTRIBUTION_SHA
    require(len(exact_sources) == 18, "Unexpected exported source/control inventory")
    for name, digest in exact_sources.items():
        body = current(name)
        require(sha(body) == digest, "Accepted source/control differs: " + name)
        for revision in (SOURCE, EVIDENCE, PROOF_MERGE, BASE, args.seed):
            require(committed(revision, name) == body,
                    "Accepted source/control not preserved at " + revision + ": " + name)

    packet_manifest_bytes = current(PACKET + "publication-manifest.json")
    require(sha(packet_manifest_bytes) == PACKET_MANIFEST_SHA,
            "Permanent packet inventory changed")
    packet_manifest = parse(packet_manifest_bytes)
    packet_paths = set(packet_manifest["files"]) | {"publication-manifest.json"}
    require(len(packet_paths) == 61, "Wrong permanent packet count")
    require(set(tree(args.seed, PACKET)) == {PACKET + name for name in packet_paths},
            "Tracked permanent packet membership differs")
    disk_paths = {str(path.relative_to(repo / PACKET))
                  for path in (repo / PACKET).rglob("*") if path.is_file()}
    require(disk_paths == packet_paths
            and not any(path.is_symlink() for path in (repo / PACKET).rglob("*")),
            "Permanent packet working-tree membership differs")
    total_bytes = len(packet_manifest_bytes)
    for name, item in packet_manifest["files"].items():
        body = current(PACKET + name)
        require(len(body) == item["bytes"] and sha(body) == item["sha256"]
                and blob(body) == item["git_blob_sha1"], "Packet file changed: " + name)
        require(len(body) <= 524288, "Unexpected oversized published packet file")
        total_bytes += len(body)
    require(total_bytes == 8980986, "Permanent packet total bytes differ")
    parts = js(PACKET + "original-artifact.parts/manifest.json")
    zip_parts = []
    for index, part in enumerate(parts["parts"], 1):
        require(part["index"] == index and part["path"] == f"part-{index:04d}.bin",
                "Part order differs")
        zip_parts.append(current(PACKET + "original-artifact.parts/" + part["path"]))
    original_zip = b"".join(zip_parts)
    require(len(zip_parts) == 15 and len(original_zip) == 7692358
            and sha(original_zip) == ZIP_SHA and blob(original_zip) == ZIP_BLOB,
            "Permanent parts no longer reconstruct the accepted original ZIP")
    require(sha(current(OWN + "independent-acceptance-run13.json"))
            == "747d7ffb3bba3dc13beef137740c54eeaf3abace46c2421fd96d72dac284b390",
            "Original independent acceptance changed")
    require(sha(current(OWN + "independent-reconstruction-acceptance-run13.json"))
            == "622a7245e80fe6136365afb4888d9b8c6545103f89875bbacbcac9ca82db208b",
            "Independent reconstruction acceptance changed")

    old, new = [js("blueprint/milestones.json", revision)
                for revision in (BASE, None)]
    require(differences(old, new) == {"nodes"}, "Milestone-level metadata changed")
    require([n["id"] for n in old["nodes"]] == [n["id"] for n in new["nodes"]],
            "Active node membership or order changed")
    old_nodes = {n["id"]: n for n in old["nodes"]}
    new_nodes = {n["id"]: n for n in new["nodes"]}
    require(len(old_nodes) == len(old["nodes"]) == len(new_nodes) == len(new["nodes"]),
            "Duplicate active action")
    require(differences(old_nodes, new_nodes) == {ACTION},
            "Another active action changed")
    original = js(OWN + "original-action.json")
    require(old_nodes[ACTION] == original, "Publication base does not retain the original action")
    source_nodes = {n["id"]: n for n in js("blueprint/milestones.json", SOURCE)["nodes"]}
    require(source_nodes[ACTION] == original, "Accepted source action differs")
    require(differences(old_nodes[ACTION], new_nodes[ACTION])
            == {"status", "files", "evidence"}, "Original contract fields changed")
    node = new_nodes[ACTION]
    require(original["status"] == "open" and node["status"] == "proved",
            "Expected only Open to Formalized")
    expected_citations = ["JainFirst/Unconditional/DiscEquationContinuity/" + name + ".lean"
                          for name in ("Main", "Readers", "Generic", "Audit")]
    require(node["files"] == expected_citations, "Incorrect ordered action source citations")
    require(isinstance(node["evidence"], str) and node["evidence"].strip(),
            "Missing publication evidence explanation")
    require(all(new_nodes[key]["status"] == "proved" for key in node["needs"]),
            "The promoted action still has an unfinished prerequisite")
    before_counts = Counter(n["status"] for n in old_nodes.values())
    after_counts = Counter(n["status"] for n in new_nodes.values())
    expected_counts = before_counts.copy()
    expected_counts["open"] -= 1
    expected_counts["proved"] += 1
    require(after_counts == expected_counts, "Unexpected aggregate status change")

    catalogue_old, catalogue = [js("blueprint/atomic/catalogue.json", revision)
                               for revision in (BASE, None)]
    require(differences(catalogue_old, catalogue) == {"nodes", "sourceEvidence"},
            "Other catalogue metadata changed")
    require([n["id"] for n in catalogue_old["nodes"]] == [n["id"] for n in catalogue["nodes"]],
            "Catalogue membership or order changed")
    old_catalogue_nodes = {n["id"]: n for n in catalogue_old["nodes"]}
    catalogue_nodes = {n["id"]: n for n in catalogue["nodes"]}
    require(len(old_catalogue_nodes) == len(catalogue_old["nodes"])
            == len(catalogue_nodes) == len(catalogue["nodes"]), "Duplicate catalogue node")
    require(differences(old_catalogue_nodes, catalogue_nodes) == {ACTION},
            "Another preserved catalogue action changed")
    require(all(catalogue_nodes[key] == value for key, value in new_nodes.items()),
            "Catalogue and active action records disagree")
    require(KEY not in catalogue_old["sourceEvidence"]
            and differences(catalogue_old["sourceEvidence"], catalogue["sourceEvidence"]) == {KEY},
            "Another source-evidence record changed")

    audit_old, audit = [js("blueprint/evidence/complete-source-audit.json", revision)
                       for revision in (BASE, None)]
    require(KEY not in audit_old and differences(audit_old, audit)
            == {"sourceSha256", "statusCounts", "activeContracts", KEY},
            "Another source-audit field changed")
    require(differences(audit_old["activeContracts"], audit["activeContracts"]) == {ACTION},
            "Another action's source audit changed")
    require(all(audit["sourceSha256"].get(name) == digest
                for name, digest in audit_old["sourceSha256"].items()),
            "An existing reviewed source fingerprint changed or vanished")
    require(set(audit["sourceSha256"]) - set(audit_old["sourceSha256"])
            == set(proof_files) - set(audit_old["sourceSha256"]),
            "Unexpected source-audit additions")
    require(all(audit["sourceSha256"].get(name) == digest
                for name, digest in proof_files.items()), "Missing accepted source fingerprints")
    require(audit["statusCounts"] == dict(after_counts), "Audit counts do not match actual actions")

    builder_body = current("blueprint/build.py")
    require(builder_body == committed(BASE, "blueprint/build.py")
            == committed(args.seed, "blueprint/build.py"),
            "The normal blueprint builder changed")
    builder_api = runpy.run_path(str(repo / "blueprint/build.py"),
                                run_name="independent_publication_builder_api")
    require(builder_api["reviewed_action_digest"](original)
            == acceptance["action"]["original_reviewed_action_digest"],
            "Original reviewed contract digest differs")
    source_review = audit["activeContracts"][ACTION]
    require(source_review["nodeSha256"] == builder_api["reviewed_action_digest"](node),
            "Published source audit does not bind the exact new action")
    require(source_review["reviewBasis"] and source_review["sourceChecks"],
            "Missing original-contract review basis")
    check_paths = [entry["path"] for entry in source_review["sourceChecks"]]
    expected_checks = {"JainFirst/Unconditional/DiscEquationContinuity/" + name + ".lean"
                       for name in ("Main", "Readers", "Generic")}
    require(len(check_paths) == 9 and set(check_paths) == expected_checks,
            "Unexpected actual source-check paths or declaration count")

    # Independently bind the concrete metadata records to the accepted source;
    # no producer boolean grants mathematical or compiler acceptance.
    check_scoped_records(catalogue["sourceEvidence"][KEY], audit[KEY],
                         audit_old["activeContracts"][ACTION], source_review,
                         receipt, acceptance, proof_files, args.seed,
                         before_counts, after_counts, current, len(evidence_tree),
                         len(new_nodes), sum(len(n["needs"]) for n in new_nodes.values()))

    def ready(n, nodes):
        return n["status"] == "open" and all(nodes[k]["status"] == "proved" for k in n["needs"])
    readiness_changes = {key for key in old_nodes
                         if ready(old_nodes[key], old_nodes) != ready(new_nodes[key], new_nodes)}
    allowed_owners = readiness_changes | {ACTION}
    old_svg = ET.fromstring(committed(BASE, "blueprint/dependency_graph.svg"))
    new_svg = ET.fromstring(current("blueprint/dependency_graph.svg"))
    xml_changes = []
    allowed_attrs = {"fill", "stroke", "stroke-width", "data-inputs-formalized",
                     "{http://www.w3.org/1999/xlink}title"}

    def compare_elements(left, right, owner=None):
        require(left.tag == right.tag and left.text == right.text and left.tail == right.tail
                and len(left) == len(right), "SVG geometry/text/order changed")
        if left.get("class") == "node":
            owner = left.attrib["id"].removeprefix("node-")
        for key in set(left.attrib) | set(right.attrib):
            if left.get(key) != right.get(key):
                require(owner in allowed_owners and key in allowed_attrs,
                        "SVG change outside derived status/readiness styling")
                xml_changes.append({"node": owner, "attribute": key,
                                    "before": left.get(key), "after": right.get(key)})
        for a, b in zip(left, right):
            compare_elements(a, b, owner)
    compare_elements(old_svg, new_svg)
    require({change["node"] for change in xml_changes} == allowed_owners,
            "SVG status/readiness changes do not match actual action changes")

    headers = []
    for page in (committed(BASE, "blueprint/index.html"), current("blueprint/index.html")):
        found = re.findall(rb"<header>.*?</header>", page, re.S)
        require(len(found) == 1, "Unexpected blueprint header structure")
        headers.append(found[0])
    def normalize_header(header):
        return re.sub(rb"(Formalized|Open|Conditional|Open with formalized inputs) \([0-9]+\)",
                      rb"\1 (#)", header)
    require(normalize_header(headers[0]) == normalize_header(headers[1]),
            "Header changed beyond numerical status counts")
    require(not re.search(rb"Archived routes|revision subtitle|verification|producer|platform|replay|integration",
                          headers[1], re.I), "Operational prose added to the blueprint header")

    preserved = {
        name: entry[2] for name, entry in base_tree.items()
        if name.startswith(("blueprint/", "paper/"))
        and name not in METADATA and not name.startswith(OWN)
    }
    for name, digest in preserved.items():
        require(seed_tree.get(name) == base_tree[name],
                "Claims/history/layout/paper changed in setup: " + name)
    # The Git diff gate above verifies all tracked working-tree paths as well.
    writes = []
    builder_output = io.StringIO()
    def compare_write(path, text, *unused_args, **unused_kwargs):
        path = path.resolve()
        require(path.is_relative_to(repo), "Builder writes outside repository")
        relative = str(path.relative_to(repo))
        require(relative in {"blueprint/index.html", "blueprint/dependency_graph.svg",
                             "blueprint/archived.html", "blueprint/bundled.html"},
                "Normal builder attempted an unexpected write: " + relative)
        existing = current(relative).decode()
        if relative == "blueprint/index.html":
            expression = r'("generated": ")[^"\n]+(")'
            require(len(re.findall(expression, text)) == len(re.findall(expression, existing)) == 1,
                    "Unexpected generated timestamp fields")
            text = re.sub(expression, r"\1<generation-time>\2", text)
            existing = re.sub(expression, r"\1<generation-time>\2", existing)
        require(text == existing, "Actual builder does not reproduce " + relative)
        writes.append(relative)
        return len(text)

    previous_argv = sys.argv
    sys.argv = [str(repo / "blueprint/build.py")]
    try:
        with patch.object(Path, "write_text", compare_write), \
             patch.object(Path, "write_bytes", side_effect=ValueError("Unexpected binary builder write")), \
             patch.object(subprocess, "run", side_effect=ValueError("Frozen builder attempted a subprocess")), \
             redirect_stdout(builder_output):
            runpy.run_path(str(repo / "blueprint/build.py"), run_name="__main__")
    finally:
        sys.argv = previous_argv
    require(len(writes) == len(set(writes)) == 4
            and set(writes) == {"blueprint/index.html", "blueprint/dependency_graph.svg",
                               "blueprint/archived.html", "blueprint/bundled.html"},
            "Actual builder did not produce precisely the four normal outputs")
    require(git("status", "--porcelain=v1", "-z", "--untracked-files=all") == before_status,
            "Read-only review changed the prepared working tree")
    require(current(WORKFLOW) == committed(args.seed, WORKFLOW),
            "Temporary workflow changed during preparation/review")

    report.update({
        "accepted": True, "prepared_worktree_review": True,
        "seed_commit": args.seed, "metadata_base": BASE,
        "metadata_base_tree": BASE_TREE, "source_preserving_proof_merge": PROOF_MERGE,
        "publication_bootstrap": BOOTSTRAP, "accepted_evidence_commit": EVIDENCE,
        "accepted_mathematical_source": SOURCE, "original_executed_integration": INTEGRATION,
        "changed_metadata_paths": sorted(changed), "changed_action": ACTION,
        "changed_action_fields": ["evidence", "files", "status"],
        "original_contract_unchanged": True, "all_other_actions_unchanged": True,
        "active_actions": len(new_nodes), "catalogue_actions": len(catalogue_nodes),
        "arrows": sum(len(n["needs"]) for n in new_nodes.values()),
        "status_counts_before": dict(before_counts), "status_counts_after": dict(after_counts),
        "source_control_configuration_files_preserved": len(exact_sources),
        "accepted_evidence_files_preserved": len(evidence_tree),
        "accepted_packet_files": 61, "accepted_packet_bytes": total_bytes,
        "accepted_original_zip_sha256": ZIP_SHA, "accepted_original_zip_git_blob": ZIP_BLOB,
        "accepted_reference_files_verified": sorted(referenced_files),
        "source_file_sha256": proof_files,
        "original_compiler_audit_summary": acceptance["execution"]["audit_summary"],
        "claims_history_layout_paper_paths_preserved": len(preserved),
        "readiness_changes": sorted(readiness_changes),
        "svg_only_status_and_readiness_changes": xml_changes,
        "header_only_count_changes": True,
        "builder_replay": {"actual_unchanged_builder_executed": True,
                           "builder_sha256": sha(builder_body), "arguments": [],
                           "freeze_or_relayout_used": False, "output_writes_intercepted": True,
                           "files_written_by_replay": 0, "reproduced_outputs": writes,
                           "comparison_ignores_only_generated_timestamp": True,
                           "stdout": builder_output.getvalue()},
        "temporary_workflow": {"path": WORKFLOW, "unchanged_from_seed": True,
                               "sha256": sha(current(WORKFLOW)),
                               "must_be_removed_before_final_delivery": True},
        "final_delivery_allowed_scope": sorted(METADATA) + [OWN],
        "new_lean_execution_claimed": False,
        "fresh_proof_validator_rerun": False,
        "reviewed_metadata_sha256": {name: sha(current(name)) for name in sorted(METADATA)},
        "limitations": [
            "This report reviews the prepared working tree at the supplied immutable setup commit, before the workflow's commit.",
            "The accepted mathematical source and hosted compiler execution remain unchanged; this is a metadata/builder review.",
            "The workflow's committed output and the later deletion-only workflow cleanup require separate Git tree verification before merge."
        ],
    })


def check_scoped_records(catalogue_record, audit_record, old_source_review,
                         source_review, receipt, acceptance, proof_files, seed,
                         before_counts, after_counts, current, evidence_files,
                         active_nodes, active_edges):
    checked_base = "91b15b1071cda809af2291ec25274899fa6ec472"
    common = {
        "proofSourceCommit": SOURCE, "originalCIIntegration": INTEGRATION,
        "actualCheckedBase": checked_base, "subsequentSourcePreservingMerge": PROOF_MERGE,
        "evidenceCommit": EVIDENCE, "run": 48199369452, "attempt": 1,
        "acceptance": "evidence/disc-equation-continuity-31c2/acceptance.json",
        "acceptanceSha256": ACCEPTANCE_SHA,
    }
    require(set(catalogue_record) == set(common) | {"current", "records"},
            "Unexpected scoped catalogue fields")
    require(catalogue_record["current"] is True
            and all(catalogue_record.get(k) == v for k, v in common.items()),
            "Catalogue provenance differs from the actual accepted execution")
    records = catalogue_record["records"]
    require(isinstance(records, list) and len(records) == 10,
            "Catalogue must preserve all ten accepted source records")
    record_paths = [record["path"] for record in records]
    require(len(set(record_paths)) == 10 and set(record_paths) == set(proof_files),
            "Catalogue source inventory differs")
    for record in records:
        require(record == {"path": record["path"],
                           "sourceSha256": proof_files[record["path"]],
                           "activeSupport": [ACTION]},
                "Source-evidence record does not exclusively support the original action")

    audit_extra = {
        "action": ACTION, "statusChange": "open -> proved",
        "artifact": 16236870084, "independentReviews": acceptance["reviews"],
        "sourceSha256": proof_files, "freshOwnedRoots": 10,
        "auditSummary": acceptance["execution"]["audit_summary"],
        "originalContractUnchanged": True, "newLeanRunClaimed": False,
        "nodesAdded": 0, "nodesRemoved": 0, "arrowsAdded": 0, "arrowsRemoved": 0,
        "scope": (
            "Publish the already independently accepted complete original same-W "
            "positive-scale disc-equation continuity action. The source-preserving "
            "merge and this metadata delivery are subsequent publication steps; "
            "no new mathematical source or Lean execution."
        ),
    }
    require(audit_record == {**common, **audit_extra},
            "Scoped audit record misstates accepted source, evidence, scope or history")
    require(audit_record["originalContractUnchanged"] is True
            and audit_record["newLeanRunClaimed"] is False,
            "Incorrect mathematical/publication boundary")
    require(differences(old_source_review, source_review)
            == {"nodeSha256", "reviewBasis", "sourceChecks"},
            "Unexpected own-action source-review edits")
    require(source_review["reviewBasis"] == old_source_review["reviewBasis"] + [KEY],
            "An earlier review basis was removed or changed")

    prefix = "JainFirst/Unconditional/DiscEquationContinuity/"
    namespace = "JainFirst.Unconditional.DiscEquationContinuity."
    declarations = [
        ("Main", "LocalC1Equation", 38),
        ("Main", "pulledEquation_zero", 50),
        ("Main", "original_disc_equation_continuity", 87),
        ("Readers", "pulledEquation", 90),
        ("Readers", "readers_ae", 63),
        ("Readers", "valueReader_eq", 76),
        ("Generic", "UniformStateC1On", 26),
        ("Generic", "UniformStateC1On.postcomp_isometry", 46),
        ("Generic", "exists_uniformC1_of_restoredModel", 82),
    ]
    require(len(source_review["sourceChecks"]) == len(declarations),
            "Wrong number of original-source declarations")
    for check, (module, name, line) in zip(source_review["sourceChecks"], declarations):
        path = prefix + module + ".lean"
        require(set(check) == {"path", "declaration", "line", "sourceSha256",
                               "materialHypotheses", "role"},
                "Unexpected source-check fields")
        require(check["path"] == path and check["declaration"] == namespace + name
                and check["line"] == line and check["sourceSha256"] == proof_files[path],
                "Actual source declaration binding differs")
        require(isinstance(check["materialHypotheses"], str)
                and check["materialHypotheses"].strip()
                and isinstance(check["role"], str) and check["role"].strip(),
                "Missing source-check mathematical role/hypotheses")
        actual_line = current(path).decode().splitlines()[line - 1]
        require(re.match(r"(?:def|theorem)\s+" + re.escape(name) + r"(?:\s|[(:]|$)", actual_line),
                "The cited accepted declaration is not at its recorded source location")

    expected_receipt = {
        "schema": "disc-equation-continuity-metadata-preparation-v1",
        "status": "prepared", "action": ACTION,
        "acceptedProofSource": SOURCE, "acceptedIntegration": INTEGRATION,
        "actualCheckedBase": checked_base, "acceptedEvidence": EVIDENCE,
        "base": BASE, "proofMerge": PROOF_MERGE, "bootstrap": BOOTSTRAP, "seed": seed,
        "builder": "blueprint/build.py",
        "builderSha256": sha(current("blueprint/build.py")), "builderExitCode": 0,
        "preservationPassed": True, "newLeanRunClaimed": False,
        "changedPaths": ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                         "blueprint/evidence/complete-source-audit.json",
                         "blueprint/index.html", "blueprint/dependency_graph.svg"],
        "countsBefore": dict(before_counts), "countsAfter": dict(after_counts),
        "originalNodeSha256": acceptance["action"]["original_reviewed_action_digest"],
        "newNodeSha256": source_review["nodeSha256"],
        "sourceSha256": proof_files, "acceptanceSha256": ACCEPTANCE_SHA,
        "acceptedEvidenceFilesPreserved": evidence_files,
        "activeNodeCount": active_nodes, "activeEdgeCount": active_edges,
        "outputSha256": {name: sha(current(name)) for name in METADATA},
        "historicalRenderedPagesUnchanged": ["blueprint/archived.html", "blueprint/bundled.html"],
        "independentReviewRequiredBeforeCommit": True,
    }
    require(receipt == expected_receipt,
            "Producer receipt does not match the independently observed prepared result")
    require(receipt["preservationPassed"] is True
            and receipt["newLeanRunClaimed"] is False
            and receipt["independentReviewRequiredBeforeCommit"] is True,
            "Producer receipt incorrectly states its acceptance boundary")


def cli():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--seed", required=True)
    parser.add_argument("--report", required=True, type=Path)
    args = parser.parse_args()
    args.repo = args.repo.resolve()
    if not args.report.is_absolute():
        args.report = args.repo / args.report
    report = {"schema": "independent-equation-publication-review-31c2/v1",
              "reviewer": "/root/rank_gaps", "accepted": False,
              "prepared_worktree_review": False,
              "checker_sha256": sha(Path(__file__).read_bytes())}
    try:
        main(args, report)
    except Exception as error:
        report["error"] = f"{type(error).__name__}: {error}"
    require(args.report.resolve() == (args.repo / REPORT).resolve(), "Unexpected report path")
    require(not args.report.exists(), "Review output already exists")
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"accepted": report["accepted"],
                      "prepared_worktree_review": report["prepared_worktree_review"],
                      "report": str(args.report), "error": report.get("error")}))
    if not report["accepted"]:
        raise SystemExit(1)


if __name__ == "__main__":
    cli()
