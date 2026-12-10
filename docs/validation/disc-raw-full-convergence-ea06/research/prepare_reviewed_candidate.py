#!/usr/bin/env python3
"""Dormant, local-only raw-disc metadata preparation and complete-render comparison.

No Lean, network, Git writes, commits, refs, status publication or acceptance is
performed here. A separately reviewed, exact admission manifest must replace the
UNSEALED pin before this program can create its private output directory or write
any repository file. The original failed main628 archive comparison is retained;
the one independently reviewed archive correction is checked as an exact output.
"""

import argparse
from collections import Counter
import copy
import datetime as dt
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import xml.etree.ElementTree as ET

sys.dont_write_bytecode = True
ADMISSION_SHA256 = "UNSEALED"
BASELINE = "628243e6fa28dbad03ba1635af1357f921dd28a4"
BASELINE_TREE = "056dcfee7d64967a87da8fb8e4cadab4fc9434ac"
BASELINE_INPUTS_SHA = "2d89603998908de71729b678580a310565d31814c67ed7086fe4fa26435f9b9b"
BASELINE_FAILURE_SHA = "c7afdf173b62476ea82f316855030d601e9c0456186b9bb45e2997ddac8024e7"
ARCHIVE_SHA = "1e39fc9220f15db844767b4d80edfec3a8d893ba19aa68835605a71d0763a374"
ARCHIVE_REVIEW_SHA = "b97d9fb2529b5daf551238c745e302b9014505bea4f94ee52af62c38799a4a12"
BUILDER_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
PROPOSAL_BLOB = "f34036a0fe5903de8e16504cddfd7e012e30a19c"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
TARGET = "collar-coverage--disc-raw-full-convergence"
TARGET_DIGEST = "87af4ba5cdf8fcdc90a2ef081564058c37b37c3f42bca9cf3d328a260a3747b5"
PREFIX = "JainFirst/Unconditional/DiscRawFullConvergence/"
MODULE_PREFIX = "JainFirst.Unconditional.DiscRawFullConvergence."
EVIDENCE = "docs/validation/disc-raw-full-convergence-ea06/"
SECTION = "discRawFullConvergenceEa06"
ROOTS = ("Assembly", "Audit", "Configuration", "ContractAudit", "EnergyClass",
         "Faces", "NativeRecovery", "Paper", "PhysicalDiscJets", "SameMap")
OWNED = tuple(PREFIX + name + ".lean" for name in ROOTS)
ORIGINS = {MODULE_PREFIX + name for name in ROOTS if name != "Audit"}
NEEDS = [
    "ordinary-low-dimensional-compactification--disc-face-buildings",
    "ordinary-low-dimensional-compactification--disc-gauge-clauses",
    "ordinary-low-dimensional-compactification--disc-vertex-map-clauses",
    "equation-convergence--punctured-level-clauses",
    "collar-coverage--disc-physical-jets",
    "face-pregluing--disc-coherent-finite-energy",
]
BEFORE_COUNTS = {"proved": 613, "open": 97, "conditional": 12}
AFTER_COUNTS = {"proved": 613, "open": 96, "conditional": 13}
COUNT_DOC_SHA = {
    "README.md": "ae28a7c7e2ef09f9fbb077fabe72b0ee45a4dbc7af6a8e4c3371be9d170a93e2",
    "blueprint/README.md": "65834b25ce7ad7220713e74a79d9b19076378146b204b4ca700445cbcc71ebc7",
    "leftover_plan.md": "6f2894d0639d85acfae9a0ed57622dc46fa96d14c5d1ed04a8921a9586127c5f",
}
# Archive is last, matching the separately reviewed ten-file byte transport.
METADATA = (
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
    "blueprint/dependency_graph.svg", "README.md", "blueprint/README.md",
    "leftover_plan.md", "blueprint/archived.html",
)
REPORT_PATH = EVIDENCE + "full-packet-verification-report.json.gz"
GENERATED = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
SVG_NS = "http://www.w3.org/2000/svg"
XLINK_NS = "http://www.w3.org/1999/xlink"
ET.register_namespace("", SVG_NS)
ET.register_namespace("xlink", XLINK_NS)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=pairs)


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def canonical(name):
    require(isinstance(name, str) and name and "\\" not in name, "Invalid path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and str(p) == name and ".." not in p.parts,
            "Noncanonical relative path: " + name)
    return name


def regular(root, name):
    path = root / canonical(name)
    require(path.is_file() and not path.is_symlink(), "Missing regular file: " + name)
    require(path.resolve().is_relative_to(root), "Path escapes repository: " + name)
    for parent in path.parents:
        if parent == root:
            break
        require(not parent.is_symlink(), "Symlink parent: " + name)
    return path


def bounded(path, limit=64 * 1024**2):
    require(path.is_file() and not path.is_symlink() and 0 <= path.stat().st_size <= limit,
            "Missing or oversized input: " + str(path))
    data = path.read_bytes()
    require(len(data) <= limit, "Input grew beyond limit")
    return data


def record(root, name):
    path = regular(root, name)
    data = bounded(path)
    return {"path": name, "bytes": len(data), "sha256": sha(data), "git_blob": blob(data),
            "mode": "100755" if stat.S_IMODE(path.stat().st_mode) & 0o111 else "100644"}


def filesystem(root):
    rows = {}
    total = 0
    for directory, directories, files in os.walk(root, followlinks=False):
        if Path(directory) == root:
            directories[:] = [name for name in directories if name != ".git"]
        for name in directories:
            require(not (Path(directory) / name).is_symlink(), "Symlink directory in candidate")
        for name in files:
            relative = (Path(directory) / name).relative_to(root).as_posix()
            row = record(root, relative)
            rows[relative] = row
            total += row["bytes"]
            require(total <= 1024**3 and len(rows) <= 20000, "Candidate inventory exceeds bound")
    return rows


def digest_action(node):
    bare = {k: v for k, v in node.items() if k not in GENERATED}
    return sha(json.dumps(bare, ensure_ascii=False, sort_keys=True).encode())


def nodes(data):
    result = {node["id"]: node for node in data["nodes"]}
    require(len(result) == len(data["nodes"]) == 722, "Active node inventory changed")
    require(sum(len(node["needs"]) for node in result.values()) == 1814, "Arrow inventory changed")
    return result


def payload(text):
    marker = "\nconst data = "
    require(text.count(marker) == 1, "Expected one whole-page payload")
    start = text.index(marker) + len(marker)
    value, end = json.JSONDecoder(object_pairs_hook=pairs).raw_decode(text, start)
    require(text[end:].startswith(";\nconst nodes = new Map("), "Wrong payload boundary")
    return value


def utc(value):
    result = dt.datetime.fromisoformat(value)
    require(result.tzinfo is not None and result.utcoffset() == dt.timedelta(0), "Non-UTC time")
    return result


def evidence_input(repo, admission, key):
    item = admission["records"][key]
    require(set(item) == {"path", "sha256"}, "Unexpected evidence identity schema: " + key)
    require(item["path"].startswith(EVIDENCE), "Evidence outside the owned prefix")
    raw = bounded(regular(repo, item["path"]))
    require(sha(raw) == item["sha256"], "Evidence identity mismatch: " + key)
    return decode(raw), item


def admission_gate(repo, args):
    require(re.fullmatch(r"[0-9a-f]{64}", ADMISSION_SHA256) is not None,
            "Dormant source: exact independently reviewed admission is not sealed")
    admission_raw = bounded(args.admission)
    require(sha(admission_raw) == ADMISSION_SHA256, "Unreviewed admission manifest")
    admission = decode(admission_raw)
    require(admission["schema"] == "ea06-disc-raw-final-metadata-admission/v1"
            and admission["repository"] == REPOSITORY and admission["action"] == TARGET
            and admission["baseline_commit"] == BASELINE
            and admission["baseline_tree"] == BASELINE_TREE, "Wrong admission scope")
    acceptance, acceptance_id = evidence_input(repo, admission, "original_contract_acceptance")
    require(acceptance["schema"] == "ea06-disc-raw-original-contract-acceptance/v1"
            and acceptance["result"] == "accepted" and acceptance["repository"] == REPOSITORY
            and acceptance["action"] == TARGET, "No actual original-contract acceptance")
    disposition = acceptance["disposition"]
    require(disposition["target_status"] == "conditional" and disposition["needs"] == NEEDS
            and disposition["full_labelled_class_input_remains_explicit"] is True
            and disposition["finite_energy_does_not_supply_class"] is True,
            "Conditional/full-class boundary was changed")
    report_id = admission["records"]["full_packet_report"]
    require(set(report_id) == {"path", "sha256", "uncompressed_sha256", "uncompressed_bytes"}
            and report_id["path"] == REPORT_PATH, "Wrong full report transport identity")
    report_gzip = bounded(regular(repo, REPORT_PATH), 16 * 1024**2)
    require(sha(report_gzip) == report_id["sha256"], "Report gzip identity changed")
    with gzip.open(regular(repo, REPORT_PATH), "rb") as stream:
        report_raw = stream.read(64 * 1024**2 + 1)
    require(len(report_raw) <= 64 * 1024**2
            and len(report_raw) == report_id["uncompressed_bytes"]
            and sha(report_raw) == report_id["uncompressed_sha256"]
            == acceptance["full_packet_report_sha256"], "Full report is not exact lossless accepted data")
    report = decode(report_raw)
    require(report["schema"] == "jain-disc-raw-ea06-independent-packet-reconciliation/v1"
            and report["github_run_conclusion"] == "success", "Wrong or unsuccessful packet report")
    for key in ("input_boundary_stable", "eighty_four_prerequisites_passed",
                "ten_owned_fresh_roots_passed", "finite_source_bound_audit_ledger_checked",
                "all_compiler_import_artifacts_reconciled",
                "complete_direct_project_package_and_stock_runtime_companions_checked"):
        require(report[key] is True, "Packet prerequisite not passed: " + key)
    require(report["inherited_project_modules"] == 2851
            and report["project_source_graph_modules"] == 2945
            and report["exact_output_facets"] == 564
            and len(report["pinned_git_sources"]) == 2953, "Wrong full packet scope")
    cache = report["prerequisite_cache_reconciliation"]
    require(cache["historical_compilations"] == 84 and cache["current_requalifications"] == 84
            and cache["owned_outputs_admitted"] == [], "Owned output freshness boundary changed")
    for accept_key, report_key in (
        ("proof_commit", "proof_commit"), ("controller_commit", "controller_commit"),
        ("run_id", "hosted_run"), ("run_attempt", "attempt"),
        ("artifact_id", "github_artifact_id"), ("outer_zip_sha256", "outer_zip_sha256"),
        ("raw_archive_sha256", "archive_sha256"),
        ("full_packet_verifier_sha256", "review_script_sha256"),
        ("finite_reader_sha256", "finite_ledger_reader_sha256"),
        ("finite_criteria_sha256", "finite_ledger_criteria_sha256"),
        ("finite_ledger_report_sha256", "finite_ledger_report_sha256")):
        require(acceptance[accept_key] == report[report_key], "Accepted packet identity differs: " + accept_key)
    invocation, invocation_id = evidence_input(repo, admission, "full_packet_invocation")
    require(invocation_id["sha256"] == acceptance["full_packet_invocation_sha256"]
            and invocation["schema"] == "ea06-disc-raw-verifier-invocation/v1"
            and type(invocation["exit_code"]) is int and invocation["exit_code"] == 0
            and invocation["input_boundary_stable"] is True
            and invocation["report_identity_matches"] is True
            and invocation["report_sha256"] == sha(report_raw)
            and invocation["verifier_sha256"] == report["review_script_sha256"],
            "No successful exact verifier invocation")
    for key in ("proof_commit", "controller_commit", "hosted_run", "attempt"):
        require(invocation[key] == report[key], "Invocation authority differs: " + key)
    require(invocation["input_files_sha256"] == invocation["input_files_sha256_after"]
            and invocation["invocation_driver_sha256"] == invocation["invocation_driver_sha256_after"],
            "Invocation inputs or driver changed")
    ledger, ledger_id = evidence_input(repo, admission, "finite_ledger_report")
    require(ledger_id["sha256"] == report["finite_ledger_report_sha256"]
            and ledger["schema"] == "ea06-disc-raw-finite-ledger-reconciliation/v1"
            and ledger["result"] == "finite-ledger-consistent"
            and ledger["input_boundary_stable"] is True
            and ledger["proof_commit"] == report["proof_commit"]
            and ledger["reader_sha256"] == report["finite_ledger_reader_sha256"]
            and ledger["inputs_sha256"]["criteria"] == report["finite_ledger_criteria_sha256"],
            "Finite ledger not bound to the accepted packet")
    audit = report["audit_summary"]
    require(ledger["summary"] == audit and audit["origins"] == 9
            and audit["required_public"] == 74 and audit["contracts"] == 4
            and audit["declarations"] == len(ledger["declarations"])
            == report["finite_actual_declarations"], "Audit inventory differs")
    require(all(audit[key] is True for key in ("no_owned_axioms", "no_unsafe", "no_partial", "no_sorry"))
            and set(audit["distinct_axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
            "Recursive axiom or declaration safety boundary differs")
    require(ledger["contracts"] == report["exact_contract_certificate_rows"]
            and len(ledger["contracts"]) == 4, "Actual independent contract certificates differ")
    ac = acceptance["audit_counts"]
    require(ac["origins"] == 9 and ac["required_public_heads"] == 74
            and ac["contract_certificates"] == 4 and ac["declarations"] == audit["declarations"],
            "Original-contract acceptance audits a different inventory")
    source_hashes = {}
    for path, expected in report["pinned_git_sources"].items():
        raw = bounded(regular(repo, path))
        require(sha(raw) == expected["sha256"] and blob(raw) == expected["git_blob"],
                "Actual checked proof source differs: " + path)
        if path in OWNED:
            source_hashes[path] = sha(raw)
    require(set(source_hashes) == set(OWNED) and acceptance["source_sha256"] == source_hashes,
            "Original acceptance does not cover exactly the ten final sources")
    for path, expected in report["controller_files"].items():
        require(sha(bounded(regular(repo, path))) == expected, "Current controller source differs: " + path)
    by_name = {row["name"]: row for row in ledger["declarations"]}
    checks = acceptance["source_checks"]
    require(isinstance(checks, list) and checks, "Missing independent application source checks")
    covered = set()
    for check in checks:
        require(set(check) == {"path", "declaration", "line", "materialHypotheses"},
                "Unexpected source-check schema")
        name = check["declaration"]
        require(name in by_name and by_name[name]["required_public"] is True
                and by_name[name]["exported"] is True and by_name[name]["private"] is False,
                "Source check is not an actual required public head")
        owner = by_name[name]["module"]
        require(owner in ORIGINS and check["path"] == owner.replace(".", "/") + ".lean"
                and isinstance(check["materialHypotheses"], str) and check["materialHypotheses"].strip(),
                "Source check changed original owner or omitted hypotheses")
        lines = regular(repo, check["path"]).read_text().splitlines()
        require(type(check["line"]) is int and 1 <= check["line"] <= len(lines)
                and name.split(".")[-1] in lines[check["line"] - 1], "Source navigation line differs")
        covered.add(owner)
    require(covered == ORIGINS, "Independent source checks omit an originating module")
    archive_review, archive_id = evidence_input(repo, admission, "archive_correction_review")
    require(archive_id["sha256"] == ARCHIVE_REVIEW_SHA, "Unreviewed archive correction")
    # Its exact independently read source receipt is the authority; no invented
    # result-field spelling or replacement archive identity is accepted.
    require(isinstance(archive_review, dict), "Malformed archive review")
    return admission, acceptance, report, ledger, source_hashes


def prepare_values(repo, proposal, acceptance, report, sources, before, admission_records):
    milestones = decode(before[METADATA[0]])
    catalogue = decode(before[METADATA[1]])
    audit = decode(before[METADATA[2]])
    old_nodes, old_catalogue = nodes(milestones), {n["id"]: n for n in catalogue["nodes"]}
    require(dict(Counter(n["status"] for n in old_nodes.values())) == BEFORE_COUNTS,
            "Current peer status counts differ")
    old_target = old_nodes[TARGET]
    require(old_target == old_catalogue[TARGET] and digest_action(old_target) == TARGET_DIGEST
            and old_target["needs"] == NEEDS and old_target["status"] == "open", "Original target changed")
    require(audit["statusCounts"] == BEFORE_COUNTS and audit["activeNodeCount"] == 722
            and audit["activeEdgeCount"] == 1814 and len(audit["sourceSha256"]) == 3248
            and set(audit["activeContracts"]) == set(old_nodes), "Current source audit differs")
    require(SECTION not in audit and SECTION not in catalogue["sourceEvidence"], "Evidence key already exists")
    approved = proposal["proposed_after_acceptance"]
    allowed = {"status", "files", "evidence", "conditionalOn"}
    require({k: v for k, v in approved.items() if k not in allowed}
            == {k: v for k, v in old_target.items() if k not in allowed}, "Proposal changed original contract")
    require(approved["status"] == "conditional" and approved["needs"] == NEEDS
            and approved["files"] == old_target["files"] + list(OWNED), "Proposal source or input scope changed")
    new_target = copy.deepcopy(old_target)
    for key in allowed:
        new_target[key] = copy.deepcopy(approved[key])
    pending = ("Actual fresh compilation, complete evidence reconciliation and independent original-contract "
               "acceptance must be bound to this record before activation.")
    require(new_target["evidence"].count(pending) == 1, "Proposal activation wording changed")
    final = ("Accepted strict packet and complete provenance reconciliation: " + REPORT_PATH
             + "; independent original-contract acceptance: "
             + admission_records["original_contract_acceptance"]["path"] + ".")
    new_target["evidence"] = new_target["evidence"].replace(pending, final)
    new_milestones = copy.deepcopy(milestones)
    new_catalogue = copy.deepcopy(catalogue)
    for data in (new_milestones, new_catalogue):
        for index, node in enumerate(data["nodes"]):
            if node["id"] == TARGET:
                data["nodes"][index] = copy.deepcopy(new_target)
    section = {
        "action": TARGET, "statusChange": "open -> conditional", "proofSourceCommit": report["proof_commit"],
        "controllerCommit": report["controller_commit"], "integrationBaseline": BASELINE,
        "producerRun": report["hosted_run"], "producerAttempt": report["attempt"],
        "artifactId": report["github_artifact_id"], "outerZipSha256": report["outer_zip_sha256"],
        "rawArchiveSha256": report["archive_sha256"],
        "verification": copy.deepcopy(admission_records["full_packet_report"]),
        "verificationInvocation": copy.deepcopy(admission_records["full_packet_invocation"]),
        "originalContractAcceptance": copy.deepcopy(admission_records["original_contract_acceptance"]),
        "finiteLedger": copy.deepcopy(admission_records["finite_ledger_report"]),
        "freshRoots": 10, "origins": 9, "requiredPublicHeads": 74, "contractCertificates": 4,
        "actualDeclarations": report["finite_actual_declarations"], "sourceSha256": sources,
        "statusCountsBefore": BEFORE_COUNTS, "statusCountsAfter": AFTER_COUNTS,
        "conditionalOn": copy.deepcopy(new_target["conditionalOn"]),
        "fullLabelledClassInputRemainsExplicit": True, "finiteEnergyDoesNotSupplyClass": True,
        "originalStatementAssumptionsAndSixNeedsPreserved": True,
        "addedActions": [], "retiredActions": [], "arrowsAdded": 0, "arrowsRemoved": 0,
        "archiveCorrection": {"path": "blueprint/archived.html", "sha256": ARCHIVE_SHA,
                              "review": copy.deepcopy(admission_records["archive_correction_review"]),
                              "scope": "Only the stale active navigation index loses the eleven previously retired peer IDs."},
    }
    new_catalogue["sourceEvidence"][SECTION] = copy.deepcopy(section)
    new_audit = copy.deepcopy(audit)
    new_audit["statusCounts"] = dict(AFTER_COUNTS)
    for path, digest in sources.items():
        require(path not in new_audit["sourceSha256"], "Owned source was already audited in baseline")
        new_audit["sourceSha256"][path] = digest
    review = new_audit["activeContracts"][TARGET]
    require(review["nodeSha256"] == TARGET_DIGEST, "Original source review target differs")
    review["nodeSha256"] = digest_action(new_target)
    for key in ("original_contract_acceptance", "finite_ledger_report"):
        path = admission_records[key]["path"]
        require(path not in review["reviewBasis"], "Review basis already present")
        review["reviewBasis"].append(path)
    review["sourceChecks"].extend(copy.deepcopy(acceptance["source_checks"]))
    review["scope"] = ("Accepted same-family raw full-convergence deduction on all original ordinary and local-S faces. "
        "The original ingredient-only source checks are retained as historical checks. Physical jets, the existing "
        "conditional native-recovery route and the separately supplied full signed labelled class remain explicit; "
        "finite energy does not prove the class. Same C, full chords, side, node, marked representative and physical "
        "epsilon are retained. No collar, injectivity, coverage or unconditional Jain theorem is inferred.")
    new_audit[SECTION] = copy.deepcopy(section)
    require(len(new_audit["sourceSha256"]) == 3258, "Wrong exact source-audit extension")
    for old, new, extra in ((milestones, new_milestones, False),
                            (catalogue, new_catalogue, True)):
        reversed_value = copy.deepcopy(new)
        for i, node in enumerate(reversed_value["nodes"]):
            if node["id"] == TARGET:
                reversed_value["nodes"][i] = copy.deepcopy(old_target)
        if extra:
            require(reversed_value["sourceEvidence"].pop(SECTION) == section,
                    "Catalogue evidence extension differs")
        require(reversed_value == old, "A non-target record or metadata field changed")
    reversed_audit = copy.deepcopy(new_audit)
    require(reversed_audit.pop(SECTION) == section, "Source audit extension differs")
    reversed_audit["statusCounts"] = copy.deepcopy(audit["statusCounts"])
    reversed_audit["activeContracts"][TARGET] = copy.deepcopy(audit["activeContracts"][TARGET])
    for path, digest in sources.items():
        require(reversed_audit["sourceSha256"].pop(path) == digest, "Owned source identity differs")
    require(reversed_audit == audit, "An unrelated source-audit record changed")
    updates = {METADATA[0]: encoded(new_milestones), METADATA[1]: encoded(new_catalogue),
               METADATA[2]: encoded(new_audit)}
    newest = "**722 actions and 1814 arrows: 613 Formalized, 96 Open and 13 Conditional**"
    old_current = "**722 actions and 1814 arrows: 613 Formalized, 97 Open and 12 Conditional**"
    stale_headline = "**733 actions and 1875 arrows: 613 Formalized, 108 Open and 12 Conditional**"
    for name in COUNT_DOC_SHA:
        text = before[name].decode()
        require(text.count(old_current) == 1, "Current count sentence changed: " + name)
        text = text.replace(old_current, newest)
        if name != "leftover_plan.md":
            require(text.count(stale_headline) == 1, "Previous headline count changed: " + name)
            text = text.replace(stale_headline, newest)
        link = ("../" if name == "blueprint/README.md" else "") + EVIDENCE + "README.md"
        note = ("The [same-family raw disc convergence deduction](" + link + ") is now **Conditional** for all "
                "original ordinary stages and local-S faces, before choosing a collar. It retains the same correction "
                "family, physical scale, node and marked disc. Physical jets, the conditional native-recovery route, "
                "and the separately supplied full signed labelled class remain explicit inputs; finite energy alone "
                "does not establish that class. All six current prerequisites and the peer reductions are unchanged.\n\n")
        if name == "leftover_plan.md":
            anchor = "# Remaining work on the manuscript proof\n\n"
        else:
            anchor = "The active blueprint has "
        require(text.count(anchor) == (1 if name == "leftover_plan.md" else 2), "Document anchor changed")
        text = text.replace(anchor, anchor + note if name == "leftover_plan.md" else note + anchor, 1)
        updates[name] = text.encode()
    return updates, new_target, new_milestones, new_catalogue, new_audit


def expected_svg(before, target):
    root = ET.fromstring(before)
    matches = [g for g in root.iter("{" + SVG_NS + "}g") if g.get("id") == "node-" + TARGET]
    require(len(matches) == 1 and matches[0].get("class") == "node", "Missing target SVG node")
    group = matches[0]
    require(group.get("data-inputs-formalized") == "false", "Unexpected pre-existing bold target")
    for tag in ("ellipse", "polygon", "path"):
        for shape in group.iter("{" + SVG_NS + "}" + tag):
            shape.set("fill", "#e5d9f2")
            shape.set("stroke", "#8a6ba6")
            shape.set("stroke-width", "1")
            shape.attrib.pop("vector-effect", None)
    for link in group.iter("{" + SVG_NS + "}a"):
        link.set("{" + XLINK_NS + "}title", target["title"] + " — Conditional · " + target["paperLabel"])
    return (ET.tostring(root, encoding="unicode") + "\n").encode()


def compare_render(repo, before, expected_raw, expected_target, baseline_page, started, finished):
    actual_page = regular(repo, "blueprint/index.html").read_text()
    actual = payload(actual_page)
    expected = copy.deepcopy(payload(baseline_page.decode()))
    old_generated = {n["id"]: n for n in expected["nodes"]}
    generated_target = copy.deepcopy(expected_target)
    for key, value in old_generated[TARGET].items():
        if key in GENERATED:
            generated_target[key] = ([{"path": name, "sha256": sha(bounded(regular(repo, name)))}
                                      for name in expected_target["files"]] if key == "sources" else copy.deepcopy(value))
    require(set(generated_target) == set(expected_target) | (set(old_generated[TARGET]) & GENERATED),
            "Generated target key inventory changed")
    for i, node in enumerate(expected["nodes"]):
        if node["id"] == TARGET:
            expected["nodes"][i] = generated_target
    stamp = actual["meta"]["generated"]
    require(utc(started) <= utc(stamp) <= utc(finished), "Generated timestamp is not the actual builder interval")
    expected["meta"]["generated"] = stamp
    expected["meta"]["source_digest"] = sha(expected_raw)
    require(actual == expected, "Complete generated payload differs beyond the one reviewed target")
    svg = expected_svg(before["blueprint/dependency_graph.svg"], expected_target)
    require(regular(repo, "blueprint/dependency_graph.svg").read_bytes() == svg,
            "Complete SVG differs beyond target status styling")
    ns = nodes(expected)
    counts = dict(Counter(n["status"] for n in ns.values()))
    require(counts == AFTER_COUNTS, "Actual rendered status counts differ")
    names = (("proved", "Formalized"), ("partial", "Partial"), ("open", "Open"), ("conditional", "Conditional"))
    legend = "\n".join(f'    <span><i class="key {key}"></i>{label} ({counts[key]})</span>'
                       for key, label in names if counts.get(key, 0))
    ready = sum(n["status"] == "open" and all(ns[d]["status"] == "proved" for d in n["needs"])
                for n in ns.values())
    if ready:
        legend += '\n    <span><i class="key inputs-formalized"></i>Open with formalized inputs (' + str(ready) + ')</span>'
    template = regular(repo, "blueprint/template.html").read_text()
    for marker in ("/*BLUEPRINT_DATA*/", "<!--BLUEPRINT_DAG-->", "<!--BLUEPRINT_LEGEND-->"):
        require(template.count(marker) == 1, "Template substitution boundary changed")
    page = template.replace("/*BLUEPRINT_DATA*/", json.dumps(expected, ensure_ascii=False).replace("<", "\\u003c"))
    page = page.replace("<!--BLUEPRINT_DAG-->", svg.decode()).replace("<!--BLUEPRINT_LEGEND-->", legend)
    require(actual_page == page, "Complete HTML/header differs from independently assembled expected page")
    require(sha(bounded(regular(repo, "blueprint/archived.html"))) == ARCHIVE_SHA,
            "Archive differs from the exact reviewed current-main baseline correction")
    return {"complete_payload_exact": True, "complete_html_and_header_exact": True,
            "complete_svg_exact_except_target_style": True, "archive_exact_reviewed_baseline_output": True,
            "actual_generated": stamp, "nodes": len(ns), "edges": 1814, "status_counts": counts}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--admission", type=Path, required=True)
    parser.add_argument("--proposal", type=Path, required=True)
    parser.add_argument("--baseline-inputs", type=Path, required=True)
    parser.add_argument("--baseline-failure-report", type=Path, required=True)
    parser.add_argument("--baseline-generated-index", type=Path, required=True)
    parser.add_argument("--baseline-generated-archive", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, out = args.repository.resolve(), args.output.resolve()
    require(repo.is_dir() and not out.exists() and not out.is_relative_to(repo)
            and not repo.is_relative_to(out), "Output must be new and disjoint from repository")
    self_sha = sha(bounded(Path(__file__).resolve()))
    admission, acceptance, report, ledger, sources = admission_gate(repo, args)
    admission_records = admission["records"]
    external_inputs = {str(path.resolve()): sha(bounded(path)) for path in
                       (args.admission, args.proposal, args.baseline_inputs,
                        args.baseline_failure_report, args.baseline_generated_index,
                        args.baseline_generated_archive)}
    original_inputs = bounded(args.baseline_inputs)
    failure_raw = bounded(args.baseline_failure_report)
    require(sha(original_inputs) == BASELINE_INPUTS_SHA and sha(failure_raw) == BASELINE_FAILURE_SHA,
            "Baseline input or original failure receipt differs")
    baseline = decode(original_inputs)
    failure = decode(failure_raw)
    require(baseline["baseline_commit"] == BASELINE and baseline["file_count"] == 5330
            and failure["baseline_commit"] == BASELINE and failure["baseline_tree"] == BASELINE_TREE
            and failure["builder_exit_code"] == 0 and failure["strict_baseline_comparison_pass"] is False,
            "Original baseline failure was replaced or hidden")
    baseline_page = bounded(args.baseline_generated_index)
    output_rows = {row["path"]: row for row in failure["outputs_after"]}
    require(sha(baseline_page) == output_rows["blueprint/index.html"]["sha256"]
            and sha(bounded(args.baseline_generated_archive)) == ARCHIVE_SHA,
            "Actual baseline generated outputs differ")
    original = filesystem(repo)
    for expected in baseline["rows"]:
        require(original.get(expected["path"]) == expected, "Candidate does not start at exact committed baseline: " + expected["path"])
    for name, digest in COUNT_DOC_SHA.items():
        require(original[name]["sha256"] == digest, "Count-document baseline differs: " + name)
    require(original["blueprint/build.py"]["sha256"] == BUILDER_SHA, "Builder source differs")
    before = {name: bounded(regular(repo, name)) for name in METADATA}
    proposal_raw = bounded(args.proposal)
    require(blob(proposal_raw) == PROPOSAL_BLOB, "Unreviewed original target proposal")
    proposal = decode(proposal_raw)
    updates, target, milestones, catalogue, source_audit = prepare_values(
        repo, proposal, acceptance, report, sources, before, admission_records)
    require(set(updates) == set(METADATA) - {"blueprint/index.html", "blueprint/dependency_graph.svg", "blueprint/archived.html"},
            "Unexpected metadata mutation scope")
    out.mkdir(parents=True)
    (out / "admitted-inputs.json").write_bytes(encoded({"admission_sha256": ADMISSION_SHA256,
        "script_sha256": self_sha, "baseline_commit": BASELINE, "proof_commit": report["proof_commit"],
        "controller_commit": report["controller_commit"], "full_packet_report_sha256": acceptance["full_packet_report_sha256"],
        "original_contract_acceptance": admission_records["original_contract_acceptance"],
        "scope": list(METADATA), "acceptance": "none; metadata preparation only"}))
    for name, raw in updates.items():
        regular(repo, name).write_bytes(raw)
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    with (out / "builder.log").open("xb") as log:
        process = subprocess.run([sys.executable, "-B", "blueprint/build.py"], cwd=repo,
                                 stdout=log, stderr=subprocess.STDOUT, check=False)
    finished = dt.datetime.now(dt.timezone.utc).isoformat()
    (out / "builder-invocation.json").write_bytes(encoded({"schema": "ea06-reviewed-candidate-builder/v1",
        "started": started, "finished": finished, "exit_code": process.returncode,
        "builder_sha256": BUILDER_SHA, "command": [sys.executable, "-B", "blueprint/build.py"],
        "lean_executed": False, "network_or_git_writes": False, "acceptance": "none"}))
    require(process.returncode == 0, "Unchanged full builder failed; retain the private candidate and logs")
    current = filesystem(repo)
    require(set(current) == set(original), "Builder added or removed a repository file")
    changed = {name for name in original if original[name] != current[name]}
    require(changed == set(METADATA), "Unexpected or missing exact nine-file delta: " + repr(sorted(changed)))
    for name in original:
        if name not in METADATA:
            require(current[name] == original[name], "Non-target input or evidence changed: " + name)
    for name, value in ((METADATA[0], milestones), (METADATA[1], catalogue), (METADATA[2], source_audit)):
        require(decode(bounded(regular(repo, name))) == value and bounded(regular(repo, name)) == updates[name],
                "Raw metadata changed during rendering: " + name)
    require(regular(repo, "blueprint/bundled.html").read_bytes()
            and current["blueprint/bundled.html"] == original["blueprint/bundled.html"], "Bundled history changed")
    comparison = compare_render(repo, before, updates[METADATA[0]], target, baseline_page, started, finished)
    require(sha(bounded(args.admission)) == ADMISSION_SHA256
            and sha(bounded(Path(__file__).resolve())) == self_sha, "Admission or script changed")
    require(all(sha(bounded(Path(path))) == expected for path, expected in external_inputs.items()),
            "External baseline/proposal/acceptance inputs changed during rendering")
    require(filesystem(repo) == current, "Repository inputs or outputs changed during final comparison")
    # Full receipt hashes and checked source/controller bytes remain in the complete
    # non-output filesystem equality above; the raw packet is not reinterpreted.
    result = {"schema": "ea06-disc-raw-candidate-metadata-and-render/v1", "acceptance": "none; final independent integration review remains required",
        "result": "exact-reviewed-candidate-prepared", "baseline_commit": BASELINE, "baseline_tree": BASELINE_TREE,
        "proof_commit": report["proof_commit"], "controller_commit": report["controller_commit"],
        "admission_sha256": ADMISSION_SHA256, "producer_sha256": self_sha,
        "full_packet_report_sha256": acceptance["full_packet_report_sha256"],
        "independent_original_contract_acceptance": admission_records["original_contract_acceptance"],
        "target": TARGET, "target_before_sha256": TARGET_DIGEST, "target_after_sha256": digest_action(target),
        "six_needs_unchanged": True, "original_statement_and_assumptions_unchanged": True,
        "same_full_class_input_explicit": True, "non_target_records_and_all_other_files_unchanged": True,
        "peer_retirements_and_current_frozen_geometry_preserved": True,
        "source_audit_count_before": 3248, "source_audit_count_after": 3258,
        "baseline_archive_failure_preserved": BASELINE_FAILURE_SHA,
        "exact_archive_correction_review": admission_records["archive_correction_review"],
        "complete_render_comparison": comparison, "files": [current[name] for name in METADATA],
        "files_before": [original[name] for name in METADATA],
        "builder_log_sha256": sha(bounded(out / "builder.log")),
        "builder_invocation_sha256": sha(bounded(out / "builder-invocation.json")),
        "no_lean_network_git_or_ref_operations": True}
    (out / "candidate-render-review.json").write_bytes(encoded(result))
    print(json.dumps({"result": result["result"], "metadata_files": 9,
                      "counts": AFTER_COUNTS, "report_sha256": sha(encoded(result)),
                      "acceptance": result["acceptance"]}), flush=True)


if __name__ == "__main__":
    main()
