#!/usr/bin/env python3
"""Validate, or explicitly apply, the one accepted disc-coordinate promotion.

Default: READ ONLY. Pass --apply to write metadata and run the normal blueprint
builder. No --freeze/--relayout, Lean invocation, commit, push or merge is made.
The accepted receipt is a gate, not a substitute for actually performing its
recorded compiler, mathematical, axiom and executed-artifact reviews.

Expected acceptance.json schema (all hashes are lowercase SHA256; commits are
full 40-character object IDs; paths are repository-relative):

  schema: "disc-slice-coordinates56-acceptance/v1"
  decision: "ACCEPTED"
  action: "collar-coverage--disc-slice-coordinates"
  repository: "gexahedron/unit-vector-flows-lean"
  source_commit: accepted PR head containing the proof sources
  tested_commit: the exact tested GitHub two-parent integration commit
  integration: {baseCommit: recorded target base, headCommit: source_commit,
                parents: [baseCommit, source_commit]}
  publication_base_commit: exact current HEAD, independently qualified
  original_node_sha256: digest of the preserved original action
  source_sha256: {path: hash}, exactly all eight SOURCE_PATHS below
  producer: {runId: positive integer, runAttempt: positive integer,
             jobId: positive integer, testedCommit: tested_commit,
             conclusion: "success"}
  checks: every CHECK_FLAGS entry below must be JSON true
  audit: {freshRoots: 8, origins: 7, declarations: positive integer,
          privateDeclarations: nonnegative integer,
          requiredPublicHeads: positive integer,
          recursiveAxioms: ["propext", "Classical.choice", "Quot.sound"]}
  reports: [{role: a REPORT_ROLES entry below, path: existing evidence path,
             sha256: its exact hash}, ...]
    All required roles must occur. Multiple source reviews may share a role;
    a report serving two roles may be listed twice. This binds the accepted
    reviews and actual-output records; it does not interpret their schemas.
  promotion: {
    evidence: reviewed final evidence text for the one action,
    node_sha256: digest of the reviewed resulting node,
    source_checks: [{path: implementation source, declaration: full Lean name,
                    line: declaration line, materialHypotheses: nonempty text,
                    role: "proof" or "statement"}, ...],
    previous_claim_sha256: hash of only our current coordination paragraph,
    coordination_paragraph: reviewed single completed/released paragraph
  }

At least one source check must cover each of the seven implementation sources.
The resulting node is the preserved original, with status="proved", the seven
implementation paths appended to its existing files, and promotion.evidence.
Its digest uses blueprint/build.py's reviewed_action_digest convention:
SHA256(json.dumps(record, ensure_ascii=False, sort_keys=True).encode()), omitting
only sources/mathReferences/mathContext/mathReferenceNote if present.

The tested integration's actual ordered parents and owned file hashes are
checked. Its base and source head must both be ancestors of publication HEAD;
the synthetic tested merge need not itself be an ancestor. All Git objects
must already be present; this checker never fetches or changes Git history.

Reports must be inside blueprint/evidence/ and cannot be files this checker
will change. The old complete source-audit
receipt and all pinned historical blobs must be present and valid. Metadata,
generated blueprint pages and frozen files must have no pre-existing Git diff;
unrelated dirty files are permitted and are never touched. Exact prepared
input hashes are checked again before writes, and accepted proof/report hashes
are checked again after the build. On failure, rollback restores a file only
if its current bytes equal a recognized explicit write by this checker.
Unexpected peer bytes are preserved and reported. Normal-builder page writes
are not attributed by guesswork: changed pages are preserved/reported on failure
for review. A uniquely named failure build log is retained separately. No
metadata is written by a dry run, including when a receipt is missing or rejected.
"""

import argparse
import collections
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ACTION = "collar-coverage--disc-slice-coordinates"
KEY = "discSliceCoordinates56"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
EVIDENCE = "blueprint/evidence/disc-slice-coordinates56"
PREFIX = "JainFirst/Unconditional/DiscSliceCoordinates/"
IMPLEMENTATION_PATHS = tuple(PREFIX + name + ".lean" for name in (
    "InverseGeometry", "Inverse", "Decay", "Completion", "EndCoordinates",
    "Main", "Consumer"))
SOURCE_PATHS = IMPLEMENTATION_PATHS + (PREFIX + "Audit.lean",)
CHECK_FLAGS = (
    "fresh_strict_builds_passed", "exhaustive_origin_audit_passed",
    "standard_three_axioms_only", "independent_source_review_passed",
    "original_contract_review_passed", "executed_artifacts_verified",
    "independent_artifact_review_passed", "publication_compatibility_passed",
)
REPORT_ROLES = {
    "strict_build", "exhaustive_axiom_audit", "source_review",
    "original_contract_review", "artifact_review", "publication_compatibility",
}
GENERATED_FIELDS = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
METADATA_PATHS = (
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/atomic/manifest.json", "blueprint/coordination.md",
)
GENERATED_PATHS = ("blueprint/index.html", "blueprint/dependency_graph.svg",
                   "blueprint/archived.html", "blueprint/bundled.html")
FROZEN_PATHS = ("blueprint/frozen.json", "blueprint/frozen.lock.json",
                "blueprint/frozen_layout.json", "blueprint/layout_areas.json")
OUTPUT_PATHS = (EVIDENCE + "/blueprint-build.log", EVIDENCE + "/preservation.json")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def digest(node):
    return sha(json.dumps({k: v for k, v in node.items()
                           if k not in GENERATED_FIELDS},
                          ensure_ascii=False, sort_keys=True).encode())


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def path_in(root, name):
    path = (root / name).resolve()
    require(path.is_relative_to(root), "Path escapes repository: " + str(name))
    return path


def read(root, name):
    return json.loads(path_in(root, name).read_bytes())


def git(root, *args):
    # A promisor checkout can otherwise fetch implicitly even for `git show`.
    environment = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")
    return subprocess.check_output(["git", *args], cwd=root, env=environment)


def check_hash(root, name, wanted):
    require(isinstance(wanted, str) and re.fullmatch(r"[0-9a-f]{64}", wanted),
            "Invalid SHA256 for " + name)
    require(sha(path_in(root, name).read_bytes()) == wanted, "Hash mismatch: " + name)


def positive_integer(value, label, zero=False):
    require(type(value) is int and value >= (0 if zero else 1),
            "Invalid integer: " + label)


def node_by_id(data, action):
    found = [n for n in data["nodes"] if n["id"] == action]
    require(len(found) == 1, "Expected one node: " + action)
    return found[0]


def recheck_hashes(root, bindings):
    for name, wanted in bindings.items():
        check_hash(root, name, wanted)


def read_optional(root, name):
    path = path_in(root, name)
    return path.read_bytes() if path.exists() else None


def rollback_recognized_writes(root, before, authored, names):
    """Never overwrite bytes that cannot be attributed to an explicit own write."""
    report = {"restored": [], "preserved_unrecognized": []}
    for name in names:
        current = read_optional(root, name)
        if current == before[name]:
            continue
        if name not in authored or current != authored[name]:
            report["preserved_unrecognized"].append(name)
            continue
        # Recheck at the restoration boundary as well. This is a guarded
        # operation, not a claim of a filesystem-wide atomic transaction.
        if read_optional(root, name) != current:
            report["preserved_unrecognized"].append(name)
            continue
        path = path_in(root, name)
        if before[name] is None:
            path.unlink()
        else:
            path.write_bytes(before[name])
        report["restored"].append(name)
    return report


def prepare(root, acceptance_name):
    receipt_raw = path_in(root, acceptance_name).read_bytes()
    receipt = json.loads(receipt_raw)
    accepted_hashes = {acceptance_name: sha(receipt_raw)}
    require(receipt["schema"] == "disc-slice-coordinates56-acceptance/v1",
            "Wrong acceptance schema")
    require(receipt["decision"] == "ACCEPTED", "Full acceptance is required")
    require(receipt["action"] == ACTION and receipt["repository"] == REPOSITORY,
            "Receipt is for another action or repository")
    for field in ("source_commit", "tested_commit", "publication_base_commit"):
        require(re.fullmatch(r"[0-9a-f]{40}", receipt[field]), "Invalid " + field)
    source = receipt["source_commit"]
    tested = receipt["tested_commit"]
    head = git(root, "rev-parse", "HEAD").decode().strip()
    require(receipt["publication_base_commit"] == head,
            "Publication HEAD changed; refresh compatibility and acceptance")
    integration = receipt["integration"]
    base = integration["baseCommit"]
    require(re.fullmatch(r"[0-9a-f]{40}", base), "Invalid integration base commit")
    require(integration["headCommit"] == source and integration["parents"] == [base, source],
            "Integration receipt must record ordered [base, accepted PR head] parents")
    require(git(root, "show", "-s", "--format=%P", tested).decode().split() == [base, source],
            "Tested integration has different actual parents")
    for ancestor in (base, source):
        git(root, "merge-base", "--is-ancestor", ancestor, "HEAD")
    for flag in CHECK_FLAGS:
        require(receipt["checks"].get(flag) is True, "Acceptance check missing: " + flag)
    producer = receipt["producer"]
    for field in ("runId", "runAttempt", "jobId"):
        positive_integer(producer[field], "producer." + field)
    require(producer["testedCommit"] == tested and producer["conclusion"] == "success",
            "Producer must be successful at the exact tested integration")
    require(set(receipt["source_sha256"]) == set(SOURCE_PATHS),
            "Source hashes must cover exactly the eight owned Lean roots")
    for name, wanted in receipt["source_sha256"].items():
        check_hash(root, name, wanted)
        require(sha(git(root, "show", source + ":" + name)) == wanted,
                "Accepted source commit has different bytes: " + name)
        require(sha(git(root, "show", tested + ":" + name)) == wanted,
                "Tested integration has different proof bytes: " + name)
        accepted_hashes[name] = wanted
    audit_counts = receipt["audit"]
    require(audit_counts["freshRoots"] == 8 and audit_counts["origins"] == 7,
            "Expected eight fresh roots and seven implementation origins")
    for field in ("declarations", "privateDeclarations", "requiredPublicHeads"):
        positive_integer(audit_counts[field], "audit." + field,
                         zero=field == "privateDeclarations")
    require(audit_counts["declarations"] >= audit_counts["privateDeclarations"] +
            audit_counts["requiredPublicHeads"], "Inconsistent audit counts")
    require(set(audit_counts["recursiveAxioms"]) ==
            {"propext", "Classical.choice", "Quot.sound"}, "Unexpected recursive axioms")
    roles = set()
    for report in receipt["reports"]:
        name = str(path_in(root, report["path"]).relative_to(root))
        require(path_in(root, name).is_relative_to(root / "blueprint/evidence"),
                "Report must be repository evidence: " + name)
        require(path_in(root, name) != path_in(root, acceptance_name),
                "The acceptance receipt cannot serve as its own evidence")
        require(name not in METADATA_PATHS + GENERATED_PATHS + OUTPUT_PATHS,
                "An accepted report cannot be a mutable promotion output: " + name)
        check_hash(root, name, report["sha256"])
        accepted_hashes[name] = report["sha256"]
        roles.add(report["role"])
    require(REPORT_ROLES <= roles, "Missing accepted evidence roles: " +
            ", ".join(sorted(REPORT_ROLES - roles)))

    original_name = EVIDENCE + "/original-action.json"
    original_raw = path_in(root, original_name).read_bytes()
    original = json.loads(original_raw)
    accepted_hashes[original_name] = sha(original_raw)
    require(original["id"] == ACTION and original["status"] == "open",
            "The preserved action is not the original open coordinate action")
    require(digest(original) == receipt["original_node_sha256"], "Original action drift")
    plan = receipt["promotion"]
    require(isinstance(plan["evidence"], str) and plan["evidence"].strip(),
            "Missing reviewed final action evidence")
    proposed = copy.deepcopy(original)
    proposed.update(status="proved", files=original["files"] + list(IMPLEMENTATION_PATHS),
                    evidence=plan["evidence"])
    require(len(proposed["files"]) == len(set(proposed["files"])), "Duplicate source citation")
    require(digest(proposed) == plan["node_sha256"], "Proposed node is not the reviewed node")
    protected = set(original) - {"status", "files", "evidence"}
    require(set(proposed) == set(original) and
            all(proposed[k] == original[k] for k in protected), "Protected contract changed")
    covered = set()
    for check in plan["source_checks"]:
        name = check["path"]
        require(name in IMPLEMENTATION_PATHS, "Unexpected new source-check path: " + name)
        positive_integer(check["line"], "source-check line")
        lines = path_in(root, name).read_text().splitlines()
        require(check["line"] <= len(lines), "Source-check line beyond file: " + name)
        declaration = check["declaration"]
        require(declaration.startswith("JainFirst.Unconditional.DiscSliceCoordinates."),
                "Unexpected declaration namespace: " + declaration)
        needle = declaration.rsplit(".", 1)[-1]
        require(re.search(r"\b(?:theorem|lemma|def|abbrev|structure|class)\s+" +
                          re.escape(needle) + r"\b", lines[check["line"] - 1]),
                "Declaration line does not match: " + declaration)
        require(check["materialHypotheses"].strip() and check["role"] in {"proof", "statement"},
                "Missing mathematical basis: " + declaration)
        covered.add(name)
    require(covered == set(IMPLEMENTATION_PATHS), "Source checks omit an implementation origin")

    # These are the exact bytes used to prepare the update. Capturing a new
    # baseline only inside apply() would silently accept an intervening edit.
    prepared_raw = {name: path_in(root, name).read_bytes()
                    for name in METADATA_PATHS + GENERATED_PATHS + FROZEN_PATHS}
    prepared_hashes = {name: sha(raw) for name, raw in prepared_raw.items()}
    milestones = json.loads(prepared_raw[METADATA_PATHS[0]])
    catalogue = json.loads(prepared_raw[METADATA_PATHS[1]])
    audit = json.loads(prepared_raw[METADATA_PATHS[2]])
    manifest = json.loads(prepared_raw[METADATA_PATHS[3]])
    require(milestones["meta"].get("sourceAudit") == "evidence/complete-source-audit.json",
            "Unexpected complete-audit binding")
    live = {n["id"]: n for n in milestones["nodes"]}
    require(len(live) == len(milestones["nodes"]), "Duplicate live action")
    require(all(live[dep]["status"] == "proved" for dep in original["needs"]),
            "An original prerequisite remains unfinished")
    require(set(audit["activeContracts"]) == set(live), "Incomplete current source audit")
    for action, node in live.items():
        require(audit["activeContracts"][action]["nodeSha256"] == digest(node),
                "Existing source-review binding has drifted: " + action)
        require(node_by_id(catalogue, action) == node, "Catalogue drift: " + action)
    for name, wanted in audit["sourceSha256"].items():
        check_hash(root, name, wanted)
    for name, wanted in manifest["preserved"].items():
        check_hash(root, "blueprint/" + name, wanted)
    for name, wanted in read(root, "blueprint/frozen.lock.json")["files"].items():
        check_hash(root, "blueprint/" + name, wanted)
    require(KEY not in audit and KEY not in manifest, "Contribution was already registered")
    for data in (milestones, catalogue):
        require(node_by_id(data, ACTION) == original, "Target no longer equals original action")
        data["nodes"] = [copy.deepcopy(proposed) if n["id"] == ACTION else n
                         for n in data["nodes"]]
    counts = dict(collections.Counter(n["status"] for n in milestones["nodes"]))
    review = audit["activeContracts"][ACTION]
    review["nodeSha256"] = digest(proposed)
    review["reviewBasis"] = review["reviewBasis"] + [KEY]
    review["sourceChecks"] = review["sourceChecks"] + plan["source_checks"]
    acceptance_relative = str(path_in(root, acceptance_name).relative_to(root))
    acceptance_blueprint = str(path_in(root, acceptance_name).relative_to(root / "blueprint"))
    acceptance_hash = sha(receipt_raw)
    audit[KEY] = {
        "actions": [ACTION], "sourceCommit": source, "testedCommit": tested,
        "integration": integration,
        "acceptance": acceptance_blueprint, "acceptanceSha256": acceptance_hash,
        "reports": receipt["reports"], **audit_counts,
        "originalStatementAssumptionsAndNeedsPreserved": True,
        "manuscriptChangeRequired": False,
    }
    audit["sourceSha256"].update(receipt["source_sha256"])
    audit["statusCounts"] = counts
    manifest[KEY] = {
        "actions": [ACTION], "addedActions": [], "retiredActions": [],
        "statusChanges": {ACTION: "open -> proved"}, "statusUnchanged": {},
        "previousRecords": "evidence/disc-slice-coordinates56/original-action.json",
        "theorems": ["JainFirst.Unconditional.DiscSliceCoordinates." + name for name in
                     ("exists_joint_original_coordinates", "retained_joint_coordinates_original_contract")],
        "sourceSha256": receipt["source_sha256"], "sourceCommit": source,
        "testedCommit": tested, "integration": integration,
        "producer": producer, "acceptance": acceptance_blueprint,
        "acceptanceSha256": acceptance_hash,
        "scope": "Only the original disc-slice-coordinates action changes from open to proved. "
                 "Its statement, assumptions, needs, identity, paper binding and selected witnesses "
                 "are unchanged. All ordinary stages, including empty, and original local-S faces "
                 "share the stated physical tolerance and value bound in the same W. No source-norm "
                 "smallness, collar, corrected solution or uniform PDE inverse is asserted. "
                 "All other actions and the frozen graph/layout are unchanged.",
        "manuscriptChangeRequired": False,
    }
    coordination = prepared_raw[METADATA_PATHS[4]].decode()
    paragraphs = coordination.split("\n\n")
    indexes = [i for i, p in enumerate(paragraphs)
               if p.startswith("Active Codex disc-slice coordinate lane")]
    require(len(indexes) == 1, "Expected exactly our active coordination paragraph")
    old_claim = paragraphs[indexes[0]]
    require(ACTION in old_claim and sha(old_claim.encode()) == plan["previous_claim_sha256"],
            "Our coordination claim changed after review")
    completed = plan["coordination_paragraph"]
    require(completed.startswith("Completed Codex disc-slice coordinate lane") and
            "RELEASED exactly `" + ACTION + "`" in completed and "\n\n" not in completed,
            "Expected one reviewed completed/released coordination paragraph")
    paragraphs[indexes[0]] = completed
    changes = {METADATA_PATHS[0]: encoded(milestones), METADATA_PATHS[1]: encoded(catalogue),
               METADATA_PATHS[2]: encoded(audit), METADATA_PATHS[3]: encoded(manifest),
               METADATA_PATHS[4]: "\n\n".join(paragraphs).encode()}
    summary = {
        "action": ACTION, "source_commit": source, "tested_commit": tested,
        "integration": integration, "publication_base_commit": head,
        "acceptance": acceptance_relative, "acceptance_sha256": acceptance_hash,
        "original_node_sha256": digest(original), "accepted_node_sha256": digest(proposed),
        "changed_node_fields": ["status", "files", "evidence"],
        "protected_node_fields_unchanged": sorted(protected),
        "action_count": len(live), "dependency_edges": sum(len(n["needs"]) for n in live.values()),
        "status_counts": counts, "previous_claim_sha256": sha(old_claim.encode()),
    }
    recheck_hashes(root, accepted_hashes)
    recheck_hashes(root, prepared_hashes)
    return changes, summary, {"accepted": accepted_hashes, "prepared": prepared_hashes}


def apply(root, changes, summary, bindings):
    touched = METADATA_PATHS + GENERATED_PATHS
    guarded = touched + FROZEN_PATHS
    dirty = git(root, "status", "--porcelain", "--", *guarded).decode()
    require(not dirty.strip(), "Shared metadata/generated/frozen files are already dirty; "
            "preserve or commit those changes before applying:\n" + dirty)
    before = {name: path_in(root, name).read_bytes() for name in guarded}
    require({name: sha(before[name]) for name in guarded} == bindings["prepared"],
            "Prepared blueprint inputs changed before apply")
    for name in OUTPUT_PATHS:
        before[name] = read_optional(root, name)
    frozen = {name: sha(before[name]) for name in FROZEN_PATHS + GENERATED_PATHS[2:]}
    require(git(root, "rev-parse", "HEAD").decode().strip() == summary["publication_base_commit"],
            "Publication HEAD changed during validation")
    recheck_hashes(root, bindings["accepted"])
    recheck_hashes(root, bindings["prepared"])
    authored = {}

    def own_write(name, raw):
        expected = authored[name] if name in authored else before[name]
        require(read_optional(root, name) == expected,
                "Concurrent edit at write boundary; preserving it: " + name)
        path_in(root, name).write_bytes(raw)
        authored[name] = raw

    build_output = ""
    try:
        for name, raw in changes.items():
            own_write(name, raw)
        for name in GENERATED_PATHS + FROZEN_PATHS:
            check_hash(root, name, bindings["prepared"][name])
        build = subprocess.run([sys.executable, "blueprint/build.py"], cwd=root, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        build_output = build.stdout
        require(build.returncode == 0, "Normal blueprint build failed:\n" + build_output)
        require(git(root, "rev-parse", "HEAD").decode().strip() == summary["publication_base_commit"],
                "Publication HEAD changed during the build")
        # Recheck the accepted proof, immutable reports, receipt and original
        # action after execution; source hashes checked only before it are stale.
        recheck_hashes(root, bindings["accepted"])
        for name, wanted in frozen.items():
            check_hash(root, name, wanted)
        for name in METADATA_PATHS:
            require(path_in(root, name).read_bytes() == changes[name],
                    "Metadata changed unexpectedly during build: " + name)
        for name in METADATA_PATHS[:2]:
            old_nodes = json.loads(before[name])["nodes"]
            new_nodes = read(root, name)["nodes"]
            require([n["id"] for n in old_nodes] == [n["id"] for n in new_nodes],
                    "Actions were added, removed or reordered: " + name)
            require([n for n in old_nodes if n["id"] != ACTION] ==
                    [n for n in new_nodes if n["id"] != ACTION], "Another action changed: " + name)
        summary.update(
            schema="disc-slice-coordinates56-blueprint-preservation/v1",
            decision="ONE_ORIGINAL_ACTION_PROMOTED_WITH_FROZEN_LAYOUT",
            all_other_node_records_unchanged=True, frozen_files_sha256=frozen,
            build_command=[sys.executable, "blueprint/build.py"], build_exit_code=build.returncode,
            changed_metadata_files=list(METADATA_PATHS),
            prepared_blueprint_sha256=bindings["prepared"],
            accepted_inputs_sha256=bindings["accepted"],
            generated_files_sha256={name: sha(path_in(root, name).read_bytes())
                                    for name in GENERATED_PATHS},
            checker_sha256=sha(Path(__file__).read_bytes()),
        )
        own_write(OUTPUT_PATHS[0], build_output.encode())
        own_write(OUTPUT_PATHS[1], encoded(summary))
        recheck_hashes(root, bindings["accepted"])
        recheck_hashes(root, summary["generated_files_sha256"])
        for name, raw in authored.items():
            require(read_optional(root, name) == raw,
                    "Concurrent edit after write; preserving it: " + name)
    except BaseException as error:
        # No blanket restore: unexpected bytes may belong to another actor.
        # In particular, do not guess whether changed builder pages are ours.
        rollback = rollback_recognized_writes(root, before, authored, touched + OUTPUT_PATHS)
        print(json.dumps({"decision": "APPLY_ABORTED", "error": str(error),
                          "rollback": rollback}, indent=2), file=sys.stderr)
        if build_output:
            suffix = 0
            while True:
                ending = "" if suffix == 0 else "." + str(suffix)
                log = path_in(root, EVIDENCE + "/blueprint-build.failed" + ending + ".log")
                try:
                    with log.open("x", encoding="utf-8") as stream:
                        stream.write(build_output)
                    break
                except FileExistsError:
                    suffix += 1
        raise
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[4])
    parser.add_argument("--acceptance", default=EVIDENCE + "/acceptance.json")
    parser.add_argument("--apply", action="store_true", help="Apply only after full accepted validation")
    args = parser.parse_args()
    root = args.repo.resolve()
    acceptance = path_in(root, args.acceptance)
    require(acceptance.is_relative_to(root / "blueprint/evidence"),
            "Acceptance receipt must be repository evidence")
    changes, summary, bindings = prepare(root, str(acceptance.relative_to(root)))
    if args.apply:
        summary = apply(root, changes, summary, bindings)
    else:
        summary.update(decision="VALIDATED_READ_ONLY_NO_FILES_CHANGED",
                       would_change_metadata_files=list(changes),
                       would_regenerate=list(GENERATED_PATHS))
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        print("Promotion refused: " + str(error), file=sys.stderr)
        sys.exit(1)
