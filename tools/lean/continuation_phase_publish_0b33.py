#!/usr/bin/env python3
"""Prepare one reviewed primary-only phase landing on an isolated feature branch.

Activation requires exact reviewed evidence. This consumes accepted immutable evidence; it
does not accept proofs, download archives, run Lean, install caches, update main,
rewrite PR143, merge a PR, or import controller/integration/verifier ancestry.
The guarded candidate publication design follows the accepted 268b publisher.
"""
import argparse
import base64
from collections import Counter
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

sys.dont_write_bytecode = True
REPO = "gexahedron/unit-vector-flows-lean"
CONTROLLER_BRANCH = "codex/publish-continuation-physical-phase-0b33"
LANDING_BRANCH = "codex/continuation-phase-reviewed-landing-0b33"
SCRIPT = "tools/lean/continuation_phase_publish_0b33.py"
WORKFLOW = ".github/workflows/continuation-phase-publish-0b33.yml"
CONFIG = "ci/lean/diagnostics/continuation-phase-publication-0b33.json"
PROPOSAL = "ci/lean/diagnostics/continuation-phase-publication-proposal-0b33.json"
PROPOSAL_SHA256 = "b7d35e0cf244c41c18d260437c009ea8ed660c41ac16ce5991f58ed0281768ec"
ACTION = "continuation-maps--breaking-phase-slice"
NEED = "continuation-maps--breaking-equation-continuity"
KEY = "continuationPhysicalPhase0b33"
PHASE = "JainFirst/Unconditional/ContinuationPhysicalPhase/"
DATED = "blueprint/evidence/continuation-physical-phase-20261209-0b33/"
HISTORY = "blueprint/atomic/history/continuation-physical-phase-0b33-before.json"
PRIMARY = "22ae26adfe77c13985f3ca9af270aec517201d19"
PRIMARY_TREE = "612451d99921747483fe5fc558cc4dfca6f269f2"
PHASE_TREE = "af3beaff62f2e8e96b57d9ab48f62a6ae13febd8"
BUILDER_BLOB = "ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7"
AGENTS_BLOB = "e3eea0585ed8d7980872d63438d6e1a58bc98fac"
COORDINATION = "blueprint/coordination.md"
COORDINATION_BLOB = "3d87033311e42fa675f263decc385e0890e65741"
COORDINATION_PREFIXES = (
    "Active Codex continuation physical-phase lane (9 Dec, session `0b330a20fc20`",
    "Continuation physical-phase 0b33 progress (9 Dec):",
)
COORDINATION_RESULT_PREFIXES = (
    "Completed Codex continuation physical-phase lane (10 Dec, session `0b330a20fc20`",
    "Continuation physical-phase 0b33 progress (9 Dec):",
)
PRODUCER = {
    "run_id": 48425272066, "run_attempt": 1, "job_id": 148737072694,
    "source_commit": "e781f88e356706c1aa09a6e30b2601e0ef811de2",
    "source_tree": "b7c1c42932ac4e74bf2cb0451f228f891ff875f5",
    "workflow_sha": "e781f88e356706c1aa09a6e30b2601e0ef811de2",
    "artifact_id": 16346667288, "artifact_zip_bytes": 20889345,
    "artifact_digest": "sha256:20150f2508ebca08f68731c8a05109036e35bf771d41cdf0675b245c592f544f",
}
# Preserve one exact early diagnostic archive as opaque historical data only.
# It is never extracted, executed, loaded as a cache, or accepted as proof.
HISTORICAL_ARCHIVES = {
    "blueprint/evidence/continuation-physical-phase-0b33/local-early-passes/evidence.tar.gz": {
        "mode": "100644", "blob": "7cfa910b29557f7d20c02531d0ffd7fb053b6a0b",
        "bytes": 116442,
        "sha256": "fbd5197e7e3d84dde1aa12bc781453f661051845f2ecbaab9aa0aa8ffe8d15e7",
    },
}
# These two preserved original-log byte segments split a UTF-8 code point.
# They bypass only UTF-8 decoding; no NUL is allowed in either segment.
RAW_LOG_PARTS = {
    DATED + "hosted-integration-48425272066/job.log.parts/0027.bin": {
        "blob": "5f6f812b02d6ab2a1b9ca6aeb81df5e9f004702d", "bytes": 65536,
        "sha256": "3a4932009cfab8d9500cb3d3f1dff0acc4d022a9a40fce2f1774fc810c9114a0",
        "mirror": DATED + "hosted-integration-48425272066/job.log.parts-base64/0027.b64",
        "mirror_blob": "6c0ba48533f4ecc52bbd164276de66e6238aae89",
    },
    DATED + "hosted-integration-48425272066/job.log.parts/0028.bin": {
        "blob": "c15b959b5d724016a068989d5a6cc37b08321de8", "bytes": 65536,
        "sha256": "839b0ac3a74169a06b2d4ce45902e9592c53ccc773a05f05a19d3560e81d2f73",
        "mirror": DATED + "hosted-integration-48425272066/job.log.parts-base64/0028.b64",
        "mirror_blob": "8118e3f9548cf6653181881c79254f180a12991a",
    },
}
GRAFTS = (
    (PHASE.rstrip("/"), PHASE_TREE),
    (".github/workflows/continuation-native-core-check-0b33.yml", "33ddf52bd7fad146710b0ee9f4c11a485ce41320"),
    (".github/workflows/continuation-physical-phase-check-0b33.yml", "b578e46c5acce220e5ab8480f2da86f2b025bea2"),
    ("tools/lean/continuation_native_core_evidence_0b33.py", "54cdd9685b39aee7b0abe47abcca74f129cb4778"),
    ("tools/lean/continuation_phase_evidence_0b33.py", "80cbddb1837e6760645a3dc88dd1b6e4510d75e9"),
    ("ci/lean/contributions/continuation-physical-phase-20261209-0b33.json", "4ee29f3caf0fd1a74cafef05e968093a3c0f9d1b"),
    ("ci/lean/diagnostics/continuation-physical-phase-native-core-0b33.json", "3c893ef585b78c7d14880963a314f05f85dde1d9"),
    ("blueprint/evidence/continuation-physical-phase-0b33", "b63f43e8be19c41869733ba0afb182875f0c4a82"),
    (DATED.rstrip("/"), None),
    ("docs/validation/continuation-phase-slice-20261209-0b33", "ffd1d8dc3d710372160a43ae46583ea525a2abea"),
)
META = {
    "milestones": "blueprint/milestones.json",
    "catalogue": "blueprint/atomic/catalogue.json",
    "manifest": "blueprint/atomic/manifest.json",
    "audit": "blueprint/evidence/complete-source-audit.json",
}
RENDERED = {"blueprint/index.html", "blueprint/dependency_graph.svg"}
MODIFIED = set(META.values()) | RENDERED | {"blueprint/README.md", COORDINATION}
HEADING = "## Continuation physical phase 0b33: accepted conditional deduction"
SVG_NS = "http://www.w3.org/2000/svg"
XLINK_NS = "http://www.w3.org/1999/xlink"
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
GENERATED = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
APPEND_FILES = [PHASE + n + ".lean" for n in
                ("PaperPhaseContract", "PaperReferences", "ReferencePhase", "Audit")]


def require(value, message):
    if not value:
        raise RuntimeError(message)


def sha(body):
    return hashlib.sha256(body).hexdigest()


def git_blob(body):
    return hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()


def canonical(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def digest(node):
    return sha(json.dumps({k: v for k, v in node.items() if k not in GENERATED},
                          ensure_ascii=False, sort_keys=True).encode())


def pairs_unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def parse(body):
    return json.loads(body, object_pairs_hook=pairs_unique)


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical(value))


def relative(name):
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
            "invalid relative path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and "." not in p.parts
            and p.as_posix() == name, "noncanonical relative path")
    return name


def read(root, name):
    path = root / relative(name)
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root),
            "missing, symlinked or escaping input: " + name)
    return path.read_bytes()


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root)


def run(root, args, log=None):
    if log is None:
        subprocess.run(args, cwd=root, check=True)
    else:
        with log.open("wb") as stream:
            subprocess.run(args, cwd=root, check=True, stdout=stream, stderr=subprocess.STDOUT)


def object_at(root, commit, path):
    return git(root, "rev-parse", commit + ":" + relative(path)).decode().strip()


def tree_entries(root, commit, path=None):
    args = ["ls-tree", "-r", "-z", commit]
    if path is not None:
        args += ["--", relative(path)]
    result = {}
    for line in git(root, *args).split(b"\0"):
        if not line:
            continue
        metadata, raw_name = line.split(b"\t", 1)
        mode, kind, blob = metadata.decode().split()
        name = relative(raw_name.decode())
        require(name not in result, "duplicate Git tree path")
        result[name] = {"mode": mode, "type": kind, "blob": blob}
    return result


def remote_head(root, branch):
    rows = git(root, "ls-remote", "--refs", "origin", "refs/heads/" + branch).decode().splitlines()
    require(len(rows) == 1, "exact pre-created branch required: " + branch)
    value, ref = rows[0].split()
    require(ref == "refs/heads/" + branch and HEX40.fullmatch(value), "invalid remote identity")
    return value


def assert_heads(root, main):
    require(remote_head(root, "main") == main, "main advanced; re-review compatibility before publication")
    require(remote_head(root, LANDING_BRANCH) == main,
            "landing branch moved or was not pre-created at the exact reviewed main")


def git_bytes(root, commit, path):
    path = relative(path)
    row = tree_entries(root, commit, path)
    require(set(row) == {path} and row[path]["type"] == "blob"
            and row[path]["mode"] == "100644", "evidence must be one regular tracked text file")
    return git(root, "show", commit + ":" + path)


def evidence_reference(root, evidence, reference):
    require(isinstance(reference, dict) and reference.get("result") == "accepted",
            "unaccepted evidence reference")
    name = relative(reference["path"])
    require(name.startswith(DATED), "acceptance evidence must use the owned dated prefix")
    require(HEX64.fullmatch(reference["sha256"]), "immutable evidence SHA256 required")
    raw = git_bytes(root, evidence, name)
    require(sha(raw) == reference["sha256"], "accepted evidence bytes differ: " + name)
    raw.decode("utf-8")
    require(b"\0" not in raw, "binary acceptance evidence")
    return raw


def accepted_packet(root, cfg, proposal):
    evidence = cfg["evidence_commit"]
    reference = cfg["acceptance"]
    packet = parse(evidence_reference(root, evidence, reference))
    require(packet["schema"] == "continuation-phase-primary-publication-acceptance-0b33/v1"
            and packet["action"] == ACTION and packet["result"] == "accepted",
            "completed explicit publication acceptance is required")
    require(packet["main"] == {"commit": cfg["main_commit"], "tree": cfg["main_tree"]}
            and packet["primary"] == {"commit": PRIMARY, "tree": PRIMARY_TREE, "phase_tree": PHASE_TREE},
            "acceptance is for different main or primary bytes")
    require(packet["producer"] == PRODUCER, "accepted producer identity differs")
    require(packet["proposalSha256"] == PROPOSAL_SHA256, "Conditional scope was not accepted")
    require(packet["mainCompatibility"]["mainCommit"] == cfg["main_commit"],
            "compatibility review is not for this exact main")
    evidence_reference(root, evidence, packet["mainCompatibility"])
    required_roles = {"core_geometry", "analytic_reference", "signed_phase"}
    reviews = packet["mathematicalReviews"]
    require(len(reviews) == 3 and {r["role"] for r in reviews} == required_roles,
            "the three complete actual-output mathematical reviews are required")
    require(len({r["path"] for r in reviews}) == 3, "duplicate mathematical review")
    for record in reviews:
        evidence_reference(root, evidence, record)
    scope_reviews = packet["conditionalReviews"]
    require(len(scope_reviews) == 2 and len({r["path"] for r in scope_reviews}) == 2,
            "both independent Conditional-scope opinions must be bound")
    for record in scope_reviews:
        evidence_reference(root, evidence, record)
    scope = proposal["scopeReview"]
    require(any(r["path"] == scope["path"] and r["sha256"] == scope["sha256"]
                for r in scope_reviews), "literal governing scope review is absent")
    for key in ("strictGate", "auditTranscript"):
        evidence_reference(root, evidence, packet[key])
    verification = parse(evidence_reference(root, evidence, packet["artifactVerification"]))
    require(verification["schema"] == "continuation-phase-original-artifact-verification-0b33/v1",
            "unexpected original-artifact report schema")
    require(all(verification["producer"].get(k) == v for k, v in PRODUCER.items()),
            "original-artifact report binds a different producer")
    require(verification["verifier_script_sha256"] == cfg["verified_reader_script_sha256"],
            "accepted reader differs from its exact reviewed source")
    require(all(verification.get(k) is True for k in
                ("archive_integrity_verified", "source_and_receipt_consistency_verified",
                 "complete_transcript_verified")), "original artifact acceptance is incomplete")
    require(verification["fresh_roots"] == 35 and verification["owned_companions_verified"] == 210,
            "original fresh root/output scope differs")
    counts = verification["audit_row_counts"]
    require(counts["PUBLIC"] == 265 and counts["CONTRACT"] == 57
            and counts["ORIGIN"] == 34 and counts["TOTAL"] == 1,
            "complete original audit scope differs")
    require(verification["source_graph"]["source_graph_verified"] is True,
            "original producer source graph was not bound")
    require(packet["standardAxioms"] == ["propext", "Classical.choice", "Quot.sound"],
            "recursive axiom acceptance differs")
    # The machine report deliberately does not replace mathematical acceptance.
    # Independent accepted reviews above supply that separate existing requirement.
    return packet, verification


def source_checks(root):
    path = PHASE + "PaperPhaseContract.lean"
    lines = read(root, path).decode().splitlines()
    specifications = (
        ("structure", "OriginalPhysicalPhaseSlice",
         "Full physical output on the supplied original tube/source, preserving weight, full ends, planes and radius."),
        ("def", "SameOriginalGaugePhaseContinuity",
         "Dual continuity uses the same supplied original local source gauge and its native C0 certificate."),
        ("def", "PaperPhasePredecessor",
         "Same supplied retained T: whole-fibre physical readout law and original native C0 gauge availability; no phase or hFeatures premise."),
        ("def", "PaperPhaseContract",
         "The complete unchanged physical phase conclusions for all nine original paper cases and both signs."),
        ("def", "paperPhaseContract",
         "For every supplied original T and its PaperPhasePredecessor certificate, construct PaperPhaseContract for that same T at the original positive weight."),
        ("theorem", "nonempty_paperPhaseContract",
         "Existence is conditional on the same supplied T and its predecessor certificate; no new retained selector is chosen."),
    )
    rows = []
    for kind, name, hypotheses in specifications:
        hits = [i + 1 for i, line in enumerate(lines)
                if re.search(r"^" + kind + " " + re.escape(name) + r"(?:\s|\{|$)", line)]
        require(len(hits) == 1, "reviewed declaration location differs: " + name)
        rows.append({"path": path, "declaration": "JainFirst.Unconditional.ContinuationPhysicalPhase." + name,
                     "line": hits[0], "role": "statement",
                     "kind": {"def": "definition", "structure": "inductive"}.get(kind, kind),
                     "materialHypotheses": hypotheses})
    audit_path = PHASE + "Audit.lean"
    hits = [i + 1 for i, line in enumerate(read(root, audit_path).decode().splitlines())
            if line == "run_cmd do"]
    require(len(hits) == 1, "primary audit program location differs")
    rows.append({"path": audit_path, "declaration": "run_cmd: exhaustive owned primary audit program",
                 "line": hits[0], "role": "verification",
                 "materialHypotheses": "Landed primary audit source. Actual fresh acceptance is the exact primary-owner subset of the accepted e781 EquationIntegrationAudit; no separate fresh primary Audit receipt is claimed."})
    return rows


def preserve_except(before, after, allowed, label):
    for key in set(before) | set(after):
        if key not in allowed:
            require(key in before and key in after and before[key] == after[key],
                    "unrelated " + label + " change: " + key)


def coordination_overlay(root, cfg, proposal):
    raw = read(root, COORDINATION)
    require(git_blob(raw) == COORDINATION_BLOB, "coordination baseline changed; re-review the two owned paragraphs")
    spec = proposal["coordination"]
    require(spec["path"] == COORDINATION and spec["originalGitBlob"] == COORDINATION_BLOB
            and tuple(r["prefix"] for r in spec["replacements"]) == COORDINATION_PREFIXES
            and tuple(r["resultingPrefix"] for r in spec["replacements"]) == COORDINATION_RESULT_PREFIXES,
            "coordination edit scope differs")
    parts = raw.split(b"\n\n")
    original_parts = list(parts)
    selected = set()
    evidence_url = ("https://github.com/" + REPO + "/blob/" + cfg["evidence_commit"]
                    + "/" + relative(cfg["acceptance"]["path"]))
    for record in spec["replacements"]:
        matches = [i for i, part in enumerate(parts) if part.startswith(record["prefix"].encode())]
        require(len(matches) == 1, "owned coordination paragraph is missing or ambiguous")
        index = matches[0]
        require(parts[index] == record["before"].encode() and index not in selected,
                "owned coordination paragraph differs from its exact reviewed text")
        after = record["after"]
        require(after.startswith(record["resultingPrefix"]) and after.count("{ACCEPTED_EVIDENCE_URL}") == 1,
                "coordination replacement or evidence binding differs")
        replacement = after.replace("{ACCEPTED_EVIDENCE_URL}", evidence_url).encode()
        require(b"\n" not in replacement and b"\r" not in replacement and b"\0" not in replacement,
                "coordination replacement must remain one paragraph")
        parts[index] = replacement
        selected.add(index)
    require(len(selected) == 2 and {i for i, (a, b) in enumerate(zip(original_parts, parts)) if a != b} == selected,
            "coordination edits exceed the two owned paragraphs")
    require(all(a == b for i, (a, b) in enumerate(zip(original_parts, parts)) if i not in selected),
            "unowned coordination bytes changed")
    return b"\n\n".join(parts)


def metadata_overlay(root, cfg, proposal, accepted, source_hashes):
    before = {key: parse(read(root, name)) for key, name in META.items()}
    after = copy.deepcopy(before)
    original = proposal["original"]
    require(digest(original) == proposal["originalAuditNodeSha256"],
            "original phase digest differs from the governing proposal")
    for kind in ("milestones", "catalogue"):
        nodes = before[kind]["nodes"]
        require(len({n["id"] for n in nodes}) == len(nodes), "duplicate action IDs")
        require(next(n for n in nodes if n["id"] == ACTION) == original,
                "original phase action changed; re-review before publishing")
    by_id = {n["id"]: n for n in before["milestones"]["nodes"]}
    require(original["status"] == "open" and original["needs"] == [NEED]
            and "witnesses" not in original and "selectedWitnesses" not in original,
            "original status/need/witness boundary differs")
    require(by_id[NEED]["status"] == "open"
            and digest(by_id[NEED]) == proposal["originalEquationAuditNodeSha256"],
            "equation prerequisite changed; reassess Conditional status")
    require(before["milestones"]["meta"]["sourceAudit"] == "evidence/complete-source-audit.json",
            "source-audit location changed")
    old_audit = before["audit"]["activeContracts"][ACTION]
    require(old_audit["nodeSha256"] == digest(original), "original source-audit binding differs")
    target = copy.deepcopy(original)
    target.update(status="conditional", files=proposal["files"],
                  conditionalOn=proposal["conditionalOn"],
                  evidence=proposal["evidence"] + "\n\nAccepted complete evidence: " +
                  cfg["acceptance"]["path"] + ".\n\n" + proposal["additionalBoundary"] +
                  "\n\nImmutable integration-only references: " +
                  " ; ".join(proposal["integrationOnlyReferences"]))
    require(target["files"] == original["files"] + APPEND_FILES,
            "reviewed stable six-file source list differs")
    require(len(target["conditionalOn"]) == 1
            and target["conditionalOn"][0]["node"] == NEED, "conditional input differs")
    require(set(target) == set(original) | {"conditionalOn"}, "unexpected target field")
    preserve_except(original, target, {"status", "files", "evidence", "conditionalOn"}, "phase contract")
    for kind in ("milestones", "catalogue"):
        after[kind]["nodes"] = [copy.deepcopy(target) if n["id"] == ACTION else n
                                for n in after[kind]["nodes"]]
    reviewed = copy.deepcopy(old_audit)
    reviewed["nodeSha256"] = digest(target)
    reviewed["reviewBasis"] = list(dict.fromkeys(old_audit["reviewBasis"] + [KEY]))
    reviewed["sourceChecks"] = old_audit["sourceChecks"] + source_checks(root)
    after["audit"]["activeContracts"][ACTION] = reviewed
    history = {"action": ACTION, "originalReadCommit": cfg["main_commit"],
               "originalAction": original, "originalSourceAudit": old_audit,
               "preservedStatementAssumptionsAndPrerequisites": True}
    require(not (root / HISTORY).exists(), "original phase history already exists")
    packet = {
        "action": ACTION, "status": "conditional", "current": True,
        "acceptance": cfg["acceptance"], "primarySource": accepted["primary"],
        "producer": PRODUCER, "originalArtifactVerification": accepted["artifactVerification"],
        "mathematicalReviews": accepted["mathematicalReviews"],
        "conditionalReviews": accepted["conditionalReviews"],
        "mainCompatibility": accepted["mainCompatibility"],
        "conditionalOn": target["conditionalOn"], "originalActionHistory": HISTORY,
        "originalActionSha256": digest(original), "originalPrerequisites": original["needs"],
        "scope": "Complete universal supplied-T primary deduction; certified-family adapter remains integration-only.",
        "noSeparatePrimaryAuditFreshReceiptClaimed": True,
        "originalStatementAssumptionsAndNeedsPreserved": True,
        "allOtherActionsPreserved": True, "frozenStructureAndGeometryPreserved": True,
        "records": [{"path": p, "sourceSha256": h, "activeSupport": [ACTION]}
                    for p, h in sorted(source_hashes.items())],
    }
    summary = {k: packet[k] for k in ("action", "status", "acceptance", "primarySource",
               "producer", "originalActionHistory", "originalPrerequisites", "scope",
               "originalStatementAssumptionsAndNeedsPreserved", "allOtherActionsPreserved",
               "frozenStructureAndGeometryPreserved", "noSeparatePrimaryAuditFreshReceiptClaimed")}
    require(all(KEY not in mapping for mapping in
                (before["catalogue"]["sourceEvidence"], before["manifest"], before["audit"])),
            "owned publication key already exists")
    after["catalogue"]["sourceEvidence"][KEY] = packet
    after["manifest"][KEY] = summary
    after["manifest"]["preserved"][HISTORY.removeprefix("blueprint/")] = sha(canonical(history))
    after["audit"][KEY] = summary
    for name, value in source_hashes.items():
        require(name not in before["audit"]["sourceSha256"]
                or before["audit"]["sourceSha256"][name] == value,
                "a pre-existing source fingerprint would be replaced")
        after["audit"]["sourceSha256"][name] = value
    before_counts = Counter(n["status"] for n in before["milestones"]["nodes"])
    require(before["audit"]["statusCounts"] == {k: before_counts[k] for k in before["audit"]["statusCounts"]},
            "baseline status counts differ; re-review before publication")
    after_counts = Counter(n["status"] for n in after["milestones"]["nodes"])
    expected_counts = before_counts.copy()
    expected_counts["open"] -= 1
    expected_counts["conditional"] += 1
    require(after_counts == expected_counts, "status change exceeds one Open to Conditional")
    after["audit"]["statusCounts"] = {k: after_counts[k] for k in before["audit"]["statusCounts"]}
    for kind in ("milestones", "catalogue"):
        require([n["id"] for n in before[kind]["nodes"]] == [n["id"] for n in after[kind]["nodes"]],
                "node inventory/order changed")
        require(all(new == (target if old["id"] == ACTION else old)
                    for old, new in zip(before[kind]["nodes"], after[kind]["nodes"])),
                "unrelated action record changed")
    preserve_except(before["milestones"], after["milestones"], {"nodes"}, "milestones")
    preserve_except(before["catalogue"], after["catalogue"], {"nodes", "sourceEvidence"}, "catalogue")
    require(after["catalogue"]["sourceEvidence"] ==
            {**before["catalogue"]["sourceEvidence"], KEY: packet}, "unrelated source evidence change")
    preserve_except(before["manifest"], after["manifest"], {"preserved", KEY}, "manifest")
    require(after["manifest"]["preserved"] == {**before["manifest"]["preserved"],
            HISTORY.removeprefix("blueprint/"): sha(canonical(history))}, "history inventory changed")
    preserve_except(before["audit"], after["audit"],
                    {"activeContracts", "sourceSha256", "statusCounts", KEY}, "source audit")
    require(after["audit"]["activeContracts"] ==
            {**before["audit"]["activeContracts"], ACTION: reviewed}, "unrelated source-audit action changed")
    require(after["audit"]["sourceSha256"] ==
            {**before["audit"]["sourceSha256"], **source_hashes}, "unrelated source fingerprint changed")
    outputs = {META[k]: canonical(v) for k, v in after.items()}
    outputs[HISTORY] = canonical(history)
    old_readme = read(root, "blueprint/README.md")
    require(HEADING.encode() not in old_readme, "owned README section already exists")
    separator = b"" if old_readme.endswith(b"\n\n") else b"\n" if old_readme.endswith(b"\n") else b"\n\n"
    outputs["blueprint/README.md"] = old_readme + separator + (HEADING + "\n\n" + target["evidence"] + "\n").encode()
    outputs[COORDINATION] = coordination_overlay(root, cfg, proposal)
    return before, after, target, outputs


def html_payload(body):
    text = body.decode()
    marker = "const data = "
    require(text.count(marker) == 1, "generated HTML data marker differs")
    start = text.index(marker) + len(marker)
    value, length = json.JSONDecoder().raw_decode(text[start:])
    require(text[start + length:].startswith(";")
            and text[start:start + length] == json.dumps(value, ensure_ascii=False).replace("<", "\\u003c"),
            "HTML data is not the unchanged builder's JSON")
    return value


def legend(data):
    names = (("proved", "Formalized"), ("partial", "Partial"), ("open", "Open"), ("conditional", "Conditional"))
    counts = Counter(n["status"] for n in data["nodes"])
    result = "\n".join(f'    <span><i class="key {key}"></i>{label} ({counts[key]})</span>'
                       for key, label in names if counts[key])
    nodes = {n["id"]: n for n in data["nodes"]}
    ready = sum(n["status"] == "open" and all(nodes[p]["status"] == "proved" for p in n["needs"])
                for n in data["nodes"])
    if ready:
        result += ('\n    <span><i class="key inputs-formalized"></i>'
                   f'Open with formalized inputs ({ready})</span>')
    return result


def expected_html(template, data, svg):
    for marker in ("/*BLUEPRINT_DATA*/", "<!--BLUEPRINT_DAG-->", "<!--BLUEPRINT_LEGEND-->"):
        require(template.count(marker) == 1, "template marker changed")
    return template.replace("/*BLUEPRINT_DATA*/", json.dumps(data, ensure_ascii=False).replace("<", "\\u003c")).replace(
        "<!--BLUEPRINT_DAG-->", svg).replace("<!--BLUEPRINT_LEGEND-->", legend(data)).encode()


def normalized_xml(element):
    return [element.tag, sorted(element.attrib.items()), element.text, element.tail,
            [normalized_xml(child) for child in element]]


def verify_rendered(root, before_html, before_svg, after_metadata, target):
    new_svg = read(root, "blueprint/dependency_graph.svg")
    expected = ET.fromstring(before_svg)
    groups = [g for g in expected.iter(f"{{{SVG_NS}}}g") if g.get("id") == "node-" + ACTION]
    require(len(groups) == 1, "unique target SVG group required")
    group = groups[0]
    group.set("data-inputs-formalized", "false")
    for tag in ("ellipse", "polygon", "path"):
        for shape in group.iter(f"{{{SVG_NS}}}{tag}"):
            shape.set("fill", "#e5d9f2")
            shape.set("stroke", "#8a6ba6")
            shape.set("stroke-width", "1")
            shape.attrib.pop("vector-effect", None)
    for link in group.iter(f"{{{SVG_NS}}}a"):
        link.set(f"{{{XLINK_NS}}}title", f'{target["title"]} — Conditional · {target["paperLabel"]}')
    require(normalized_xml(expected) == normalized_xml(ET.fromstring(new_svg)),
            "SVG differs beyond the exact phase Conditional style; geometry must remain fixed")
    new_html = read(root, "blueprint/index.html")
    old_payload, payload = html_payload(before_html), html_payload(new_html)
    require([n["id"] for n in payload["nodes"]] == [n["id"] for n in old_payload["nodes"]],
            "rendered action inventory/order changed")
    for old, new in zip(old_payload["nodes"], payload["nodes"]):
        require(old["id"] == ACTION or old == new, "unrelated rendered action changed")
    preserve_except(old_payload, payload, {"nodes", "meta"}, "rendered top-level data")
    preserve_except(old_payload["meta"], payload["meta"], {"generated", "source_digest"}, "rendered metadata")
    require(payload["meta"]["source_digest"] == sha(read(root, META["milestones"])), "HTML source digest differs")
    require(datetime.datetime.fromisoformat(payload["meta"]["generated"]).utcoffset() == datetime.timedelta(0),
            "builder timestamp is not UTC")
    references = parse(read(root, "blueprint/math-references.json"))
    require(payload["meta"]["math_reference_digest"] == sha(read(root, "blueprint/math-references.json")),
            "mathematical reference digest differs")
    for rendered, node in zip(payload["nodes"], after_metadata["milestones"]["nodes"]):
        expected_node = copy.deepcopy(node)
        binding = references["nodes"][node["id"]]
        expected_node["sources"] = [{"path": p, "sha256": sha(read(root, p))} for p in node["files"]]
        expected_node["mathReferences"] = binding["references"]
        expected_node["mathContext"] = binding["context"]
        expected_node["mathReferenceNote"] = binding.get("note", "")
        require(rendered == expected_node, "rendered source/contract binding differs")
    template = read(root, "blueprint/template.html").decode()
    require(before_html == expected_html(template, old_payload, before_svg.decode()),
            "baseline HTML differs from its unchanged template/data/SVG")
    require(new_html == expected_html(template, payload, new_svg.decode()),
            "new HTML/header/scripts differ from the exact builder output")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", required=True, type=Path)
    args = parser.parse_args()
    controller_root = Path.cwd().resolve()
    cfg = parse(read(controller_root, CONFIG))
    require(cfg["schema"] == "continuation-phase-primary-publication-activation-0b33/v1"
            and cfg["enabled"] is True, "publication disabled; completed accepted pins are required")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_REF") == "refs/heads/" + CONTROLLER_BRANCH,
            "wrong controller repository/branch")
    controller = git(controller_root, "rev-parse", "HEAD").decode().strip()
    require(controller == os.environ.get("GITHUB_SHA"), "controller checkout/event mismatch")
    require(not git(controller_root, "status", "--porcelain", "--untracked-files=all"),
            "controller checkout must be clean")
    for key in ("main_commit", "main_tree", "evidence_commit", "dated_evidence_tree"):
        require(isinstance(cfg[key], str) and HEX40.fullmatch(cfg[key]), "immutable activation pin required: " + key)
    for key in ("controller_script_sha256", "verified_reader_script_sha256"):
        require(isinstance(cfg[key], str) and HEX64.fullmatch(cfg[key]), "reviewed source hash required: " + key)
    require(sha(read(controller_root, SCRIPT)) == cfg["controller_script_sha256"], "controller source differs")
    raw_proposal = read(controller_root, PROPOSAL)
    require(sha(raw_proposal) == PROPOSAL_SHA256, "literal reviewed Conditional proposal differs")
    proposal = parse(raw_proposal)
    require(proposal["action"] == ACTION, "wrong publication action")
    assert_heads(controller_root, cfg["main_commit"])
    work = args.work_dir.resolve()
    require(not work.is_relative_to(controller_root) and not controller_root.is_relative_to(work)
            and (not work.exists() or not any(work.iterdir())), "fresh work directory outside checkout required")
    work.mkdir(parents=True, exist_ok=True)
    review = work / "review"
    review.mkdir()
    commits = [cfg["main_commit"], PRIMARY, PRODUCER["source_commit"], cfg["evidence_commit"]]
    run(controller_root, ["git", "fetch", "--no-tags", "--filter=blob:none", "--depth=1", "origin", *commits],
        review / "fetch.log")
    require(git(controller_root, "rev-parse", cfg["main_commit"] + "^{tree}").decode().strip() == cfg["main_tree"],
            "main commit/tree mismatch")
    require(git(controller_root, "rev-parse", PRIMARY + "^{tree}").decode().strip() == PRIMARY_TREE,
            "primary tree mismatch")
    require(git(controller_root, "rev-parse", PRODUCER["source_commit"] + "^{tree}").decode().strip() == PRODUCER["source_tree"],
            "producer tree mismatch")
    accepted, verification = accepted_packet(controller_root, cfg, proposal)
    main_tree = tree_entries(controller_root, cfg["main_commit"])
    require(main_tree["blueprint/build.py"]["blob"] == BUILDER_BLOB
            and main_tree["AGENTS.md"]["blob"] == AGENTS_BLOB, "builder/policy changed; review controller applicability")
    payload = {}
    for destination, expected in GRAFTS:
        require(not any(p == destination or p.startswith(destination + "/") for p in main_tree),
                "owned landing destination already exists: " + destination)
        source = cfg["evidence_commit"] if destination == DATED.rstrip("/") else PRIMARY
        expected = cfg["dated_evidence_tree"] if expected is None else expected
        require(object_at(controller_root, source, destination) == expected, "exact graft object differs")
        entries = tree_entries(controller_root, source, destination)
        require(entries and not (set(payload) & set(entries)), "empty or overlapping owned graft")
        payload.update(entries)
    primary_dated = tree_entries(controller_root, PRIMARY, DATED.rstrip("/"))
    require(all(payload.get(p) == row for p, row in primary_dated.items()),
            "latest evidence loses or changes a primary dated record")
    phase_entries = {p: row for p, row in payload.items() if p.startswith(PHASE)}
    require(len(phase_entries) == 36
            and len([p for p in phase_entries if p.endswith(".lean") and not p.endswith(("/Audit.lean", "/NativeCoreAudit.lean"))]) == 33,
            "exact primary implementation/audit/contract inventory differs")
    producer_entries = tree_entries(controller_root, PRODUCER["source_commit"], PHASE.rstrip("/"))
    require(all(producer_entries.get(p) == row for p, row in phase_entries.items()),
            "primary bytes differ from their accepted integration counterparts")
    for forbidden in (PHASE + "EquationPredecessor.lean", PHASE + "EquationIntegrationAudit.lean"):
        require(forbidden not in phase_entries, "integration-only source entered primary payload")
    root = work / "landing"
    run(controller_root, ["git", "worktree", "add", "--detach", str(root), cfg["main_commit"]], review / "checkout.log")
    for destination, _ in GRAFTS:
        source = cfg["evidence_commit"] if destination == DATED.rstrip("/") else PRIMARY
        run(root, ["git", "checkout", source, "--", destination], review / ("graft-" + str(len(destination)) + "-" + sha(destination.encode())[:12] + ".log"))
    source_hashes = {p: sha(read(root, p)) for p in sorted(phase_entries)}
    require(accepted["sourceSha256"] == source_hashes
            and accepted["sourceGitBlobs"] == {p: row["blob"] for p, row in phase_entries.items()},
            "accepted exact primary source inventory differs")
    require(set(HISTORICAL_ARCHIVES) <= set(payload), "the preserved historical archive is missing")
    require(set(RAW_LOG_PARTS) <= set(payload), "the two preserved original log segments are missing")
    for path, row in payload.items():
        require(row["type"] == "blob" and row["mode"] in ("100644", "100755"), "nonregular owned payload")
        body = read(root, path)
        require(git_blob(body) == row["blob"], "mismatched owned payload Git blob: " + path)
        if path in HISTORICAL_ARCHIVES:
            archive = HISTORICAL_ARCHIVES[path]
            require(row["mode"] == archive["mode"] and row["blob"] == archive["blob"]
                    and len(body) == archive["bytes"] and sha(body) == archive["sha256"],
                    "historical archive differs from its exact preservation pin: " + path)
            continue
        require(b"\0" not in body, "NUL in owned text/log payload: " + path)
        if path in RAW_LOG_PARTS:
            part = RAW_LOG_PARTS[path]
            require(row["mode"] == "100644" and row["blob"] == part["blob"]
                    and len(body) == part["bytes"] and sha(body) == part["sha256"],
                    "original raw log segment differs from its exact fixed pin")
            mirror = read(root, part["mirror"])
            mirror.decode("ascii")
            require(git_blob(mirror) == part["mirror_blob"]
                    and base64.b64decode(mirror, validate=True) == body
                    and base64.b64encode(body) == mirror,
                    "original log segment differs from its strict canonical ASCII base64 mirror")
        else:
            body.decode("utf-8")
    before_html, before_svg = read(root, "blueprint/index.html"), read(root, "blueprint/dependency_graph.svg")
    before, after, target, outputs = metadata_overlay(root, cfg, proposal, accepted, source_hashes)
    for path, body in outputs.items():
        dest = root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(body)
    run(root, [sys.executable, "-B", "blueprint/build.py"], review / "blueprint-build.log")
    for path, body in outputs.items():
        require(read(root, path) == body, "builder changed reviewed metadata/history/README/coordination")
    verify_rendered(root, before_html, before_svg, after, target)
    # Normal builder validates the frozen lock and mathematical structure.
    # Complete Git comparison below also preserves all frozen/archive input bytes.
    for path in sorted(MODIFIED | {HISTORY}):
        run(root, ["git", "add", "--", path])
    require(not git(root, "diff", "--name-only", "--no-ext-diff", "--"),
            "unstaged builder or source changes remain")
    require(not git(root, "ls-files", "--others", "--exclude-standard", "-z", "--"),
            "unexpected untracked candidate files")
    candidate_tree = git(root, "write-tree").decode().strip()
    candidate_entries = tree_entries(root, candidate_tree)
    changed_existing = {p for p in main_tree if candidate_entries.get(p) != main_tree[p]}
    require(changed_existing == MODIFIED, "existing-main changes exceed exact eight-file blueprint/coordination scope")
    added = set(candidate_entries) - set(main_tree)
    require(added == set(payload) | {HISTORY}, "new paths differ from exact primary/data graft plus target history")
    require(all(candidate_entries.get(p) == row for p, row in payload.items()), "a grafted byte/mode changed")
    require(all(candidate_entries[p]["mode"] == main_tree[p]["mode"] == "100644"
                for p in MODIFIED), "blueprint/coordination file mode changed")
    require(candidate_entries[HISTORY]["mode"] == "100644"
            and candidate_entries[HISTORY]["blob"] == git_blob(outputs[HISTORY]), "history bytes/mode differ")
    for path in (SCRIPT, WORKFLOW, CONFIG, PROPOSAL):
        require(candidate_entries.get(path) == main_tree.get(path), "active publication tooling entered landing")
    for path in added:
        require(not path.startswith("JainFirst/Unconditional/ContinuationEquationContinuity/"),
                "peer predecessor source was grafted")
    diff = {
        "schema": "continuation-phase-primary-publication-diff-0b33/v1",
        "result": "passed", "action": ACTION, "mainCommit": cfg["main_commit"],
        "mainTree": cfg["main_tree"], "candidateTree": candidate_tree,
        "primary": accepted["primary"], "producer": PRODUCER,
        "allExistingMainFilesChecked": len(main_tree),
        "changedExistingFiles": [{"path": p, "before": main_tree[p], "after": candidate_entries[p]} for p in sorted(MODIFIED)],
        "addedFiles": [{"path": p, **candidate_entries[p]} for p in sorted(added)],
        "statusBefore": dict(Counter(n["status"] for n in before["milestones"]["nodes"])),
        "statusAfter": dict(Counter(n["status"] for n in after["milestones"]["nodes"])),
        "targetBeforeSha256": digest(proposal["original"]), "targetAfterSha256": digest(target),
        "allNonTargetRecordsPreserved": True, "exactTargetConditionalStyle": True,
        "coordinationOnlyTwoOwnedParagraphsChanged": True, "peerClaimsAndSharedRuntimePreserved": True,
        "allFrozenAndHistoricalFilesPreserved": True, "sourceSha256": source_hashes,
        "blueprintBuildLogSha256": sha((review / "blueprint-build.log").read_bytes()),
        "newLeanCompilation": False, "newArtifactAcceptance": False,
        "primaryAuditFreshReceiptInvented": False, "mainUpdated": False,
    }
    write(review / "target-only-diff.json", diff)
    write(review / "target-after.json", target)
    run(root, ["git", "diff", "--cached", "--no-ext-diff", "--"], review / "publication.patch")
    assert_heads(controller_root, cfg["main_commit"])
    run(root, ["git", "-c", "user.name=github-actions[bot]",
               "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
               "commit", "-m", "Publish reviewed continuation physical phase as Conditional"],
        review / "commit.log")
    candidate = git(root, "rev-parse", "HEAD").decode().strip()
    require(git(root, "rev-list", "--parents", "-n", "1", candidate).decode().split()
            == [candidate, cfg["main_commit"]], "candidate must have only the exact current-main parent")
    require(git(root, "rev-parse", "HEAD^{tree}").decode().strip() == candidate_tree,
            "committed tree differs from reviewed staged tree")
    require(not git(root, "status", "--porcelain", "--untracked-files=all"), "candidate worktree is not clean")
    result = {
        "schema": "continuation-phase-primary-publication-candidate-0b33/v1",
        "result": "candidate-verified-pending-independent-final-diff-review",
        "action": ACTION, "controller": controller, "controllerScriptSha256": sha(read(controller_root, SCRIPT)),
        "activationSha256": sha(read(controller_root, CONFIG)), "proposalSha256": PROPOSAL_SHA256,
        "mainCommit": cfg["main_commit"], "expectedLandingOldHead": cfg["main_commit"],
        "landingBranch": LANDING_BRANCH, "candidateCommit": candidate, "candidateTree": candidate_tree,
        "producer": PRODUCER, "acceptance": cfg["acceptance"],
        "runId": os.environ.get("GITHUB_RUN_ID"), "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "diffReportSha256": sha((review / "target-only-diff.json").read_bytes()),
        "updatesMain": False, "rewritesPrimaryPR143": False, "mergesPullRequest": False,
        "newLeanCompilation": False, "forcePush": False,
    }
    write(review / "candidate.json", result)
    assert_heads(controller_root, cfg["main_commit"])
    # Ordinary non-force push, matching the accepted publisher pattern. A
    # concurrent feature-branch advance is rejected by Git's fast-forward rule.
    # Main is never a push destination. Final merge still requires fresh review.
    run(root, ["git", "push", "--porcelain", "--no-follow-tags", "origin",
               candidate + ":refs/heads/" + LANDING_BRANCH], review / "push.log")
    require(remote_head(controller_root, LANDING_BRANCH) == candidate, "landing branch readback differs")
    require(remote_head(controller_root, "main") == cfg["main_commit"],
            "main advanced during feature publication; candidate requires reconciliation before review/merge")
    print("PHASE_PRIMARY_PUBLICATION_CANDIDATE " + json.dumps(result, ensure_ascii=False, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
