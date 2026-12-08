#!/usr/bin/env python3
"""Prepare one reviewed Jain action's metadata; never build, commit, push or poll CI.

Default operation is a dry run. This program is a bookkeeping guard, not a proof
or evidence reviewer. Root must supply both --accept-reviewed-evidence and an
already accepted, repository-resident JSON evidence envelope. --apply is a
separate opt-in. The blueprint builder is deliberately a separate command.

Required evidence envelope (new adapter schema, NOT a producer/reviewer schema):
  schema: "jain-first.action-metadata-acceptance.v1"
  accepted: true                       # root's mathematical/evidence acceptance
  action: <one of the two exact ACTIONS below>
  date: "YYYY-MM-DD"
  reviewKey: <unique ASCII letter followed by letters/digits/_/->
  originalNodeSha256: <builder reviewed_action_digest of unchanged Open record>
  proofSourceCommit: <40-character immutable proof source commit>
  evidenceText: <complete replacement node evidence paragraph>
  reviewBasis: <independent unchanged-contract acceptance explanation>
  scope: <precise accepted scope and retained hypotheses>
  decisionReason: <concise sentence appended to the existing keep reason>
  evidenceReview: {path: <repo-relative reviewed JSON>, sha256: <64 hex>}
  contractReview: {path: <repo-relative independent review>, sha256: <64 hex>}
  durablePacket: [{path: <repo-relative manifest/index>, sha256: <64 hex>}, ...]
  provider: {repository: "gexahedron/unit-vector-flows-lean", run: <positive int>,
             runAttempt: <positive int>, controlHead: <40 hex>,
             workflowControlCommit: <40 hex>, artifactId: <positive int>,
             archiveSha256: <64 hex>}
  ownedSources: {<repo-relative owned .lean path>: <SHA256>, ...}
  supportSources: {<repo-relative checked prerequisite .lean path>: <SHA256>, ...}
  sourceChecks: [{path: <owned or support path>, declaration: <public name>,
                 line: <actual declaration line, 1-based>,
                 materialHypotheses: <explicit reviewed hypotheses>, role: "proof"}, ...]

Evidence, review and durable-packet paths must lie under blueprint/evidence/.
ownedSources must be exactly the independently reviewed 5 geometry or 7 base
roots, including Audit and Consumer, and equal the reviewer's verified
owned_source_sha256 map. The exact existing selector theorem is a
mandatory base support check (see REQUIRED_CHECKS). No compiler counts are
invented or required in this envelope: the actual reviewer report is hash-bound.
An accepted JSON is deliberately NOT inferred from a producer success status.

The immutable proofSourceCommit remains the compiler provenance even if the
isolated checkout HEAD is a later integration commit. Every listed owned/support
source is rehashed locally. This program does not certify other inherited source
or compiled inputs at that later HEAD; their scope remains in the accepted packet.

Example invocation, only after root accepts the actual evidence:
  python3 integrate_action_metadata.py --repo /path/to/isolated/repo \
    --expected-head <current checkout commit> \
    --evidence blueprint/evidence/<accepted-envelope>.json \
    --accept-reviewed-evidence --dry-run --preview-dir /path/outside/repo/preview
Use the same arguments with --apply instead of --dry-run for local application.
The script has never been run on real metadata during its preparation/review.
"""

from __future__ import annotations

import argparse
from collections import Counter
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tempfile


SCHEMA = "jain-first.action-metadata-acceptance.v1"
PREFIX = "ordinary-low-dimensional-compactification--"
GEOMETRY = PREFIX + "native-geometry"
BASE = PREFIX + "base-index-two-breaking"
ACTIONS = {
    GEOMETRY: ("NativeRetainedUnaryGeometry", ("Core", "Stage", "Trine", "Audit", "Consumer")),
    BASE: ("NativeBaseIndexTwoBreaking", ("KernelBound", "Isolation", "Smooth", "Profiles", "Main", "Audit", "Consumer")),
}
SELECTOR = "JainFirst/Pairwise/NativeAllStageRetainedConservation.lean"
SELECTOR_HEAD = "selectedWeightOrder_with_originalPacket_retainedIndex"
REQUIRED_CHECKS = {
    GEOMETRY: (("Consumer.lean", "stage_original_contract"),
               ("Consumer.lean", "base_original_readback"),
               ("Consumer.lean", "trine_original_contract")),
    BASE: (("Main.lean", "base_requiredIndex_two_breaking"),
           ("Consumer.lean", "selected_profiles_give_native_breaking"),
           ("Consumer.lean", "required_index_one_isolated"),
           (SELECTOR, SELECTOR_HEAD)),
}
METADATA = {
    "milestones": "blueprint/milestones.json",
    "catalogue": "blueprint/atomic/catalogue.json",
    "decisions": "blueprint/atomic/decisions.json",
    "audit": "blueprint/evidence/complete-source-audit.json",
    "manifest": "blueprint/atomic/manifest.json",
}
FROZEN = ("blueprint/frozen.lock.json", "blueprint/frozen.json",
          "blueprint/frozen_layout.json", "blueprint/layout_areas.json")
GENERATED_NODE_FIELDS = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
REVIEW_STATUS = "compiler-and-exhaustive-axiom-evidence-reviewed"
REVIEW_SCOPE = "exact-pinned-owned-modules-only; mathematical-contract-review-required"
BOUNDARY = (
    "Compiler and independent evidence review apply to the immutable proof source "
    "commit and the exact separately pinned source bytes in the accepted packet. "
    "metadataBaseCommit identifies the checkout before this metadata update, not "
    "a fresh compiler run. This integration rechecks only the listed owned and "
    "support source hashes; inherited verification retains the accepted packet's scope."
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def decode(data):
    return json.loads(data, object_pairs_hook=unique_object)


def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def node_digest(node):
    record = {key: value for key, value in node.items() if key not in GENERATED_NODE_FIELDS}
    return sha256(json.dumps(record, ensure_ascii=False, sort_keys=True).encode())


def hex_value(value, length, label):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + "}", value),
            f"Invalid {label}")
    return value


def nonempty(value, label):
    require(isinstance(value, str) and value.strip(), f"Missing {label}")
    return value


def relative_path(name):
    require(isinstance(name, str) and name and "\\" not in name, "Invalid repository path")
    path = PurePosixPath(name)
    require(path.parts and not path.is_absolute() and ".." not in path.parts and path.as_posix() == name
            and path.parts[0] != ".git", f"Unsafe repository path: {name}")
    return name


def checked_path(repo, name):
    name = relative_path(name)
    path = repo / name
    require(path.resolve().is_relative_to(repo), f"Path leaves checkout: {name}")
    require(not any(p.is_symlink() for p in (path, *path.parents) if p != repo.parent),
            f"Symlink in integration path: {name}")
    return path


def git_head(repo):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()


class Inputs:
    """All read bytes are compared again immediately before local application."""

    def __init__(self, repo):
        self.repo = repo
        self.bytes = {}

    def read(self, name):
        path = checked_path(self.repo, name)
        require(path.is_file(), f"Missing input: {name}")
        data = path.read_bytes()
        if name in self.bytes:
            require(self.bytes[name] == data, f"Input changed while preparing: {name}")
        self.bytes[name] = data
        return data

    def json(self, name):
        return decode(self.read(name))

    def reference(self, ref):
        require(isinstance(ref, dict), "A file reference must be an object")
        path = relative_path(ref["path"])
        require(path.startswith("blueprint/evidence/"), f"Evidence must be durable: {path}")
        require(path not in METADATA.values(), "An evidence reference cannot name mutable integration metadata")
        digest = hex_value(ref["sha256"], 64, f"reference hash for {path}")
        data = self.read(path)
        require(sha256(data) == digest, f"Referenced evidence changed: {path}")
        return data

    def unchanged(self):
        for name, old in self.bytes.items():
            require(checked_path(self.repo, name).read_bytes() == old,
                    f"Concurrent input change; prepare again: {name}")


def validate_acceptance(inputs, evidence_path):
    require(evidence_path.startswith("blueprint/evidence/"), "Acceptance JSON must be in blueprint/evidence/")
    evidence = inputs.json(evidence_path)
    require(evidence.get("schema") == SCHEMA, "Unsupported acceptance envelope schema")
    require(evidence.get("accepted") is True, "Root has not accepted this proof/evidence packet")
    action = evidence["action"]
    require(action in ACTIONS, "This helper may update only the two claimed actions")
    require(datetime.date.fromisoformat(evidence["date"]).isoformat() == evidence["date"], "Invalid acceptance date")
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", evidence["reviewKey"]), "Invalid reviewKey")
    for name in ("evidenceText", "reviewBasis", "scope", "decisionReason"):
        nonempty(evidence[name], name)
    hex_value(evidence["proofSourceCommit"], 40, "proofSourceCommit")
    hex_value(evidence["originalNodeSha256"], 64, "originalNodeSha256")
    require(len(evidence["decisionReason"]) <= 2000, "Decision reason should be a concise accepted-result sentence")
    report = decode(inputs.reference(evidence["evidenceReview"]))
    inputs.reference(evidence["contractReview"])
    packets = evidence["durablePacket"]
    require(isinstance(packets, list) and packets, "Bind the durable packet manifest/index")
    require(len({x["path"] for x in packets}) == len(packets), "Duplicate durable-packet reference")
    for ref in packets:
        inputs.reference(ref)
    require(report.get("status") == REVIEW_STATUS and report.get("acceptance") == REVIEW_SCOPE,
            "Compiler evidence is incomplete/rejected or has an unexpected scope")
    require(report.get("incremental_status") == "incremental-build-passed" and
            report.get("fresh_status") == "fresh-compiler-pass-review-required",
            "The independent evidence review does not certify both compiler phases")
    require(report.get("all_source_and_compiled_inputs_stable") is True,
            "Independent reviewer did not confirm stable inputs")
    require(report.get("missing_dependency_companion_parts") == [], "Missing dependency companions")
    require(report.get("provider_digest_checked") is True, "Provider archive digest was not checked")
    hex_value(report.get("compiler_sha256"), 64, "reviewed compiler hash")
    provider = evidence["provider"]
    require(provider["repository"] == "gexahedron/unit-vector-flows-lean", "Wrong provider repository")
    for name in ("run", "runAttempt", "artifactId"):
        require(type(provider[name]) is int and provider[name] > 0, f"Invalid provider {name}")
    for name in ("controlHead", "workflowControlCommit"):
        hex_value(provider[name], 40, name)
    hex_value(provider["archiveSha256"], 64, "archiveSha256")
    identities = {"proof": evidence["proofSourceCommit"], "run": provider["run"],
                  "run_attempt": provider["runAttempt"], "control_head": provider["controlHead"],
                  "workflow_control_commit": provider["workflowControlCommit"],
                  "artifact_id": provider["artifactId"], "archive_sha256": provider["archiveSha256"]}
    for key, value in identities.items():
        require(report.get(key) == value, f"Accepted provider and reviewer disagree: {key}")

    folder, leaves = ACTIONS[action]
    prefix = f"JainFirst/Unconditional/{folder}/"
    expected_owned = {prefix + leaf + ".lean" for leaf in leaves}
    owned, support = evidence["ownedSources"], evidence["supportSources"]
    require(isinstance(owned, dict) and set(owned) == expected_owned, "Wrong owned-source inventory")
    require(report.get("owned_source_sha256") == owned,
            "Accepted owned hashes differ from the independently reviewed exact source bytes")
    require(isinstance(support, dict) and not (set(owned) & set(support)), "Invalid support-source inventory")
    roots = report.get("roots")
    require(isinstance(roots, list) and all(isinstance(name, str) for name in roots) and
            len(roots) == len(set(roots)) and
            {name.replace(".", "/") + ".lean" for name in roots} == expected_owned,
            "Reviewed roots do not equal this action's exact owned sources")
    sources = {**owned, **support}
    for name, digest in sources.items():
        require(name.startswith("JainFirst/") and name.endswith(".lean"), f"Not a Lean source: {name}")
        hex_value(digest, 64, f"source hash for {name}")
        require(sha256(inputs.read(name)) == digest, f"Accepted source differs at integration HEAD: {name}")
    checks = evidence["sourceChecks"]
    require(isinstance(checks, list) and checks, "Missing independently reviewed proof checks")
    checked = set()
    for check in checks:
        name, declaration, line = check["path"], check["declaration"], check["line"]
        require(name in sources and check.get("role") == "proof", "Unpinned or non-proof source check")
        nonempty(declaration, "checked declaration")
        nonempty(check["materialHypotheses"], "material hypotheses")
        require(type(line) is int and line > 0, "Invalid declaration line")
        source_lines = inputs.bytes[name].decode().splitlines()
        short = declaration.split(".")[-1]
        require(line <= len(source_lines) and re.search(
            r"^\s*(?:(?:noncomputable|private|protected)\s+)*(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+"
            + re.escape(short) + r"(?=\s|[:({\[]|$)" , source_lines[line - 1]),
            f"Declaration/line mismatch: {name}:{line} {declaration}")
        require((name, short) not in checked, "Duplicate proof check")
        checked.add((name, short))
    required = {(name if name.startswith("JainFirst/") else prefix + name, head)
                for name, head in REQUIRED_CHECKS[action]}
    require(required <= checked, "Missing original consumer/selector proof checks: " + repr(sorted(required - checked)))
    require(set(support) <= {check["path"] for check in checks}, "Support sources must have an explicit proof check")
    return evidence, sources


def prepare(repo, evidence_path, expected_head):
    inputs = Inputs(repo)
    require(git_head(repo) == expected_head, "Checkout HEAD changed or differs from --expected-head")
    evidence, sources = validate_acceptance(inputs, evidence_path)
    # Bind the durable evidence bytes to the builder's existing source-hash check,
    # as well as recording their explicit hashes in the contribution packets.
    fingerprints = {**sources, **{name: sha256(data) for name, data in inputs.bytes.items()
                                  if name.startswith("blueprint/evidence/")}}
    action, key = evidence["action"], evidence["reviewKey"]
    old = {key: inputs.json(path) for key, path in METADATA.items()}
    new = copy.deepcopy(old)
    for name in FROZEN:
        inputs.read(name)
    live = {node["id"]: node for node in old["milestones"]["nodes"]}
    catalogue = {node["id"]: node for node in old["catalogue"]["nodes"]}
    require(len(live) == len(old["milestones"]["nodes"]) and
            len(catalogue) == len(old["catalogue"]["nodes"]), "Duplicate action IDs")
    node = live[action]
    require(catalogue[action] == node, "Original catalogue/milestone records disagree")
    require(node["status"] == "open", "Only a presently Open action may be promoted")
    require(node_digest(node) == evidence["originalNodeSha256"], "Acceptance does not bind this exact Open action")
    require(all(live[dependency]["status"] == "proved" for dependency in node["needs"]),
            "An original prerequisite is not Formalized")
    require(not node.get("conditionalOn"), "Original action unexpectedly has conditional inputs")
    audit = old["audit"]
    require(set(audit["activeContracts"]) == set(live), "Incomplete baseline active-contract review")
    require(audit["activeContracts"][action]["nodeSha256"] == node_digest(node), "Stale original source review")
    require(old["decisions"]["nodes"][action]["action"] == "keep", "Action is not retained")
    require(key not in old["catalogue"].get("sourceEvidence", {}) and key not in audit,
            "reviewKey already exists; choose a fresh contribution key")
    for name, digest in fingerprints.items():
        require(name not in audit["sourceSha256"] or audit["sourceSha256"][name] == digest,
                f"A pre-existing reviewed source changed; broader review is required: {name}")
    counts_before = dict(Counter(n["status"] for n in live.values()))
    require(audit["activeNodeCount"] == len(live) and audit["activeEdgeCount"] ==
            sum(len(n["needs"]) for n in live.values()), "Baseline graph totals are stale")
    require(audit["statusCounts"] == counts_before, "Baseline status counts are stale")

    changed = copy.deepcopy(node)
    changed["status"] = "proved"
    changed["evidence"] = evidence["evidenceText"]
    changed["files"] = list(node["files"])
    for name in sources:
        if name not in changed["files"]:
            changed["files"].append(name)
    for table in (new["milestones"], new["catalogue"]):
        table["nodes"] = [copy.deepcopy(changed) if n["id"] == action else n for n in table["nodes"]]
    counts_after = dict(Counter(n["status"] for n in new["milestones"]["nodes"]))
    snapshot_name = f"blueprint/atomic/history/{key}-before.json"
    require(not checked_path(repo, snapshot_name).exists(), "Original-record snapshot already exists")
    snapshot = {
        "schema": "jain-first.single-action-before.v1", "date": evidence["date"],
        "metadataBaseCommit": expected_head, "action": action, "nodes": [node],
        "catalogueRecordIdentical": True, "decision": old["decisions"]["nodes"][action],
        "activeContract": audit["activeContracts"][action], "statusCounts": counts_before,
        "inputSha256": {path: sha256(inputs.bytes[path]) for path in METADATA.values()},
        "frozenSha256": {path: sha256(inputs.bytes[path]) for path in FROZEN},
    }
    snapshot_bytes = encode(snapshot)
    snapshot_relative = snapshot_name.removeprefix("blueprint/")
    new["manifest"]["preserved"][snapshot_relative] = sha256(snapshot_bytes)
    evidence_hash = sha256(inputs.bytes[evidence_path])
    new["catalogue"].setdefault("sourceEvidence", {})[key] = {
        "date": evidence["date"], "evidence": evidence_path.removeprefix("blueprint/"),
        "evidenceSha256": evidence_hash, "actions": [action], "current": True,
        "records": [{"path": name, "sourceSha256": digest, "activeSupport": [action]}
                    for name, digest in sources.items()],
    }
    review = new["audit"]["activeContracts"][action]
    review["nodeSha256"] = node_digest(changed)
    require(key not in review["reviewBasis"], "Duplicate review basis")
    review["reviewBasis"].append(key)
    review["sourceChecks"].extend(copy.deepcopy(evidence["sourceChecks"]))
    new["audit"]["sourceSha256"].update(fingerprints)
    new["audit"]["statusCounts"] = counts_after
    new["audit"][key] = {
        "date": evidence["date"], "actions": [action], "statusChanges": {action: "open -> proved"},
        "addedActions": [], "retiredActions": [], "arrowsAdded": 0, "arrowsRemoved": 0,
        "proofSourceCommit": evidence["proofSourceCommit"], "metadataBaseCommit": expected_head,
        "evidence": evidence_path.removeprefix("blueprint/"), "evidenceSha256": evidence_hash,
        "evidenceReview": evidence["evidenceReview"], "contractReview": evidence["contractReview"],
        "durablePacket": evidence["durablePacket"], "acceptedProvider": evidence["provider"],
        "sourceSha256": sources, "theorems": [c["declaration"] for c in evidence["sourceChecks"]],
        "reviewBasis": evidence["reviewBasis"], "scope": evidence["scope"],
        "verificationBoundary": BOUNDARY, "previousRecords": snapshot_relative,
        "statusCountsBefore": counts_before, "statusCountsAfter": counts_after,
    }
    new["decisions"]["nodes"][action]["reason"] += " " + evidence["decisionReason"].strip()

    # Verify the complete intended delta, not just the most visible contract fields.
    inverse = copy.deepcopy(new)
    for table in ("milestones", "catalogue"):
        inverse[table]["nodes"] = [copy.deepcopy(node) if n["id"] == action else n
                                   for n in inverse[table]["nodes"]]
    del inverse["catalogue"]["sourceEvidence"][key]
    inverse["audit"]["activeContracts"][action] = copy.deepcopy(audit["activeContracts"][action])
    inverse["audit"]["statusCounts"] = copy.deepcopy(audit["statusCounts"])
    for name in fingerprints:
        if name not in audit["sourceSha256"]:
            del inverse["audit"]["sourceSha256"][name]
    del inverse["audit"][key]
    inverse["decisions"]["nodes"][action] = copy.deepcopy(old["decisions"]["nodes"][action])
    del inverse["manifest"]["preserved"][snapshot_relative]
    require(inverse == old, "Unexpected metadata mutation outside the reviewed action delta")
    require({k: v for k, v in changed.items() if k not in {"status", "files", "evidence"}} ==
            {k: v for k, v in node.items() if k not in {"status", "files", "evidence"}},
            "Original mathematical contract changed")
    outputs = {METADATA[name]: encode(value) for name, value in new.items()}
    outputs[snapshot_name] = snapshot_bytes
    preview = {
        "mode": "dry-run", "action": action, "reviewKey": key, "metadataBaseCommit": expected_head,
        "proofSourceCommit": evidence["proofSourceCommit"], "verificationBoundary": BOUNDARY,
        "acceptance": {"path": evidence_path, "sha256": evidence_hash},
        "before": node, "after": changed, "sourceChecksAdded": evidence["sourceChecks"],
        "statusCountsBefore": counts_before, "statusCountsAfter": counts_after,
        "files": [{"path": name, "beforeSha256": sha256(inputs.bytes[name]) if name in inputs.bytes else None,
                   "afterSha256": sha256(data)} for name, data in outputs.items()],
        "frozenSha256Unchanged": {name: sha256(inputs.bytes[name]) for name in FROZEN},
        "builder": "Not run. Run python3 blueprint/build.py separately after reviewing the metadata diff.",
    }
    return inputs, outputs, preview


def atomic_write(path, data, mode=0o644):
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, temporary = tempfile.mkstemp(prefix=".action-metadata-", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        os.chmod(temporary, mode)
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def apply_outputs(inputs, outputs, expected_head):
    inputs.unchanged()
    require(git_head(inputs.repo) == expected_head, "Checkout HEAD changed before application")
    originals = {name: inputs.bytes.get(name) for name in outputs}
    modes = {name: stat.S_IMODE(checked_path(inputs.repo, name).stat().st_mode)
             if originals[name] is not None else 0o644 for name in outputs}
    written = []
    try:
        for name, data in outputs.items():
            path = checked_path(inputs.repo, name)
            if originals[name] is None:
                require(not path.exists(), f"Concurrent file appeared: {name}")
            else:
                require(path.read_bytes() == originals[name], f"Concurrent metadata change: {name}")
            atomic_write(path, data, modes[name])
            written.append(name)
        for name, old in inputs.bytes.items():
            if name not in outputs:
                require(checked_path(inputs.repo, name).read_bytes() == old,
                        f"Guarded input changed during application: {name}")
        for name, data in outputs.items():
            require(checked_path(inputs.repo, name).read_bytes() == data,
                    f"Output changed during application: {name}")
        require(git_head(inputs.repo) == expected_head, "Checkout HEAD changed during application")
    except BaseException:
        # Never roll back over a different concurrent writer's bytes.
        for name in reversed(written):
            path = checked_path(inputs.repo, name)
            if path.exists() and path.read_bytes() == outputs[name]:
                if originals[name] is None:
                    path.unlink()
                else:
                    atomic_write(path, originals[name], modes[name])
        raise


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--expected-head", required=True)
    parser.add_argument("--evidence", required=True, help="Repository-relative accepted evidence envelope")
    parser.add_argument("--accept-reviewed-evidence", action="store_true", required=True,
                        help="Root explicitly accepts both original-contract and exact evidence reviews")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="Default: print preview without repository writes")
    mode.add_argument("--apply", action="store_true", help="Apply to this isolated checkout only; never publish")
    parser.add_argument("--preview-dir", type=Path, help="Optional new directory OUTSIDE the repo for proposed files")
    args = parser.parse_args(argv)
    repo = args.repo.resolve()
    require(repo.is_dir(), "Missing isolated checkout")
    head = hex_value(args.expected_head, 40, "expected HEAD")
    evidence_path = relative_path(args.evidence)
    inputs, outputs, preview = prepare(repo, evidence_path, head)
    if args.preview_dir:
        preview_dir = args.preview_dir.resolve()
        require(not preview_dir.is_relative_to(repo), "Preview must be outside the repository")
        require(not preview_dir.exists(), "Preview directory already exists; use a new path")
        preview_dir.mkdir(parents=True)
        for name, data in outputs.items():
            path = preview_dir / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        (preview_dir / "integration-preview.json").write_bytes(encode(preview))
    if args.apply:
        apply_outputs(inputs, outputs, head)
        preview["mode"] = "applied-locally-not-built-or-published"
    else:
        inputs.unchanged()
        require(git_head(repo) == head, "Checkout HEAD changed while preparing preview")
    print(encode(preview).decode(), end="")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        print(f"action-metadata: {error}", file=sys.stderr)
        raise SystemExit(1)
