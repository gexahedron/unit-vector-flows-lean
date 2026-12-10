#!/usr/bin/env python3
"""Read-only, disabled-by-default exact Fredholm evidence receiver.

No Lean execution, subprocesses, cache restore, or repository mutation.
A complete verified receipt is evidence consistency, not mathematical acceptance.
"""
from __future__ import annotations

import argparse
import base64
import collections
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
REPO_ID = 1477884363
ACTION = "continuation-analysis--parameter-fredholm"
SCHEMA = "jain-lean-checkpoint-v1"
STD3 = {"propext", "Classical.choice", "Quot.sound"}
INVENTORY_SHA = "beb2ebab69e54e4fadafb865bbb578f73ffacb5eed845f342bfa78b8d72dc8e1"
CONTROLLERS = {
    "tools/lean/ci.py": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
    "tools/lean/lean_gate.py": "6ca3bf0ddf9629f721a4c1c494534d33da641d4b",
}
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
MANIFEST = "ci/lean/contributions/relative-parameter-fredholm-23c584.json"
PREFIX = "JainFirst.Unconditional.RelativeContinuationFredholm."
AUDIT_COUNTS = {
    PREFIX + "RawSectionAudit": (1, 12),
    PREFIX + "CompactAudit": (16, 1),
    PREFIX + "MovingAudit": (15, 29),
    PREFIX + "CompactSelectedAudit": (1, 5),
    PREFIX + "CompactCylindricalAudit": (1, 3),
    PREFIX + "MovingRegularAttachmentAudit": (3, 18),
}
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
ANSI = re.compile(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\))")
INFO_PREFIX = re.compile(r"^(?:(?:[^\r\n]*:\d+:\d+:\s*)?info:\s*)?")
DIAGNOSTIC = re.compile(r"^(?:(?:[^\r\n]*:\d+:\d+:\s*)?)(error|warning):")
MAX_CONTROL = 2 * 1024**2
CHUNK = 1024**2


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def no_duplicates(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON object key: " + key)
        value[key] = item
    return value


def decode_json(raw):
    try:
        return json.loads(raw, object_pairs_hook=no_duplicates)
    except (ValueError, UnicodeError) as error:
        raise VerificationError("Invalid complete JSON: " + str(error)) from error


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def canonical_relative(name):
    require(isinstance(name, str) and name and "\\" not in name, "Invalid relative path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(part not in ("", ".", "..") for part in name.split("/")),
            "Unsafe or noncanonical relative path: " + name)
    return path


def canonical_absolute(name):
    require(isinstance(name, str) and "\\" not in name, "Invalid absolute path")
    path = PurePosixPath(name)
    require(path.is_absolute() and path.as_posix() == name
            and all(part not in ("", ".", "..") for part in name.split("/")[1:]),
            "Unsafe or noncanonical absolute path: " + name)
    return path


def inside(path, prefix):
    path, prefix = canonical_absolute(path), canonical_absolute(prefix)
    try:
        return path.relative_to(prefix).as_posix()
    except ValueError as error:
        raise VerificationError("Path outside expected namespace: " + str(path)) from error


def root_stem(module):
    require(isinstance(module, str) and MODULE.fullmatch(module), "Invalid module")
    return module.replace(".", "/")


def owned_family(path, roots):
    parts = PurePosixPath(path).parts
    for module in roots:
        stem = PurePosixPath(root_stem(module))
        n = len(stem.parts)
        if len(parts) >= n and tuple(parts[-n:-1]) == stem.parts[:-1] \
                and parts[-1].startswith(stem.name + "."):
            return module
    return None


def read_bounded(path, maximum):
    with Path(path).open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(len(raw) <= maximum, "Oversized required file: " + str(path))
    return raw


class EvidenceStore:
    """Budget all retained bytes; never silently truncate a required record."""
    def __init__(self, path, limit):
        self.path = Path(path)
        self.path.mkdir(parents=True, exist_ok=False)
        self.limit, self.bytes = limit, 0
        self.files = {}

    def put(self, name, raw):
        canonical_relative(name)
        require(name not in self.files, "Repeated evidence path: " + name)
        require(self.bytes + len(raw) <= self.limit, "Retained evidence budget exceeded")
        target = self.path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        self.bytes += len(raw)
        self.files[name] = {"bytes": len(raw), "sha256": sha(raw)}
        return target

    def json(self, name, value):
        return self.put(name, encoded(value))


def validate_request(request, inventory_raw):
    require(request.get("enabled") is True,
            "Execution disabled: supply a separately reviewed, fully bound request")
    require(request.get("repository") == {"full_name": REPO, "id": REPO_ID},
            "Unexpected repository")
    require(request.get("action") == ACTION, "Unexpected action")
    require(sha(inventory_raw) == INVENTORY_SHA, "Independent expected-head inventory changed")
    inventory = decode_json(inventory_raw)
    scope = request["expected_scope"]
    implementations, audits = scope["implementation_roots"], scope["audits"]
    roots = sorted(implementations + audits)
    require(len(implementations) == 36 and len(audits) == 6 and len(roots) == 42
            and len(set(roots)) == 42, "Wrong exact42 contribution scope")
    require(set(audits) == set(AUDIT_COUNTS), "Wrong six audit modules")
    require(scope["sorted_plan_roots"] == roots and scope["base"] is None
            and scope["comparison_base"] is None and scope["whole_project"] is False
            and scope["changed_paths"] == [], "Unexpected plan route")
    require(scope["required_checks"] == 68 and scope["distinct_required_heads"] == 65,
            "Expected-head totals differ")
    pins = request["unchanged_sources"]["git_blobs"]
    expected_paths = {root_stem(m) + ".lean" for m in roots} | set(CONFIGS) \
        | set(CONTROLLERS) | {".github/workflows/lean-ci.yml", MANIFEST}
    require(set(pins) == expected_paths and len(pins) == 49, "Wrong49 source pin set")
    require(all(HEX40.fullmatch(value) for value in pins.values()), "Malformed source blob")
    require(all(pins[path] == value for path, value in CONTROLLERS.items()),
            "Controller/gate differs from reviewed schema")
    require(request["unchanged_sources"]["commit"] == request["reviewed_proof_source"]
            and HEX40.fullmatch(request["reviewed_proof_source"]), "Wrong proof source binding")
    formats = request["audit_inventory"]["formats"]
    require(len(formats) == 6 and {x["module"] for x in formats} == set(audits),
            "Wrong audit-format inventory")
    by_audit = {x["module"]: x for x in inventory["audits"]}
    require(set(by_audit) == set(audits), "Independent audit inventory differs")
    total_heads, origins = [], []
    for fmt in formats:
        module = fmt["module"]
        count_origins, count_heads = AUDIT_COUNTS[module]
        heads = by_audit[module]["heads"]
        require(fmt["audit_git_blob"] == by_audit[module]["sha"]
                == pins[root_stem(module) + ".lean"], "Auditor blob differs: " + module)
        require(len(fmt["expected_origins"]) == count_origins
                and len(set(fmt["expected_origins"])) == count_origins
                and len(heads) == fmt["expected_required_checks"] == count_heads,
                "Audit scope count differs: " + module)
        require(set(fmt["required_origins"]) == {h["name"] for h in heads}
                and set(fmt["required_origins"].values()) <= set(fmt["expected_origins"]),
                "Required-head owner map differs")
        total_heads += [h["name"] for h in heads]
        origins += fmt["expected_origins"]
    require(len(origins) == 37 and set(origins) == set(implementations),
            "Incomplete actual-origin coverage")
    require(len(total_heads) == 68 and len(set(total_heads)) == 65
            and set(total_heads) == set(inventory["distinct_heads"]),
            "Wrong68/65 expected-head inventory")
    require(set(request["audit_inventory"]["recursive_axioms_allowed"]) == STD3,
            "Axiom allowance changed")
    provider = request["provider_to_bind"]
    for field in ("run_id", "run_attempt", "job_id", "artifact_id", "artifact_bytes",
                  "checkpoint_tar_bytes", "checkpoint_file_count", "workflow_id"):
        require(type(provider.get(field)) is int and provider[field] > 0,
                "Missing positive provider binding: " + field)
    for field in ("actual_workflow_commit", "actual_workflow_git_blob", "compiled_checkout"):
        require(isinstance(provider.get(field), str) and HEX40.fullmatch(provider[field]),
                "Missing exact workflow/checkout binding: " + field)
    for field in ("artifact_sha256", "checkpoint_tar_sha256"):
        require(isinstance(provider.get(field), str) and HEX64.fullmatch(provider[field]),
                "Missing exact archive binding: " + field)
    require(provider["compiled_checkout"] == provider["actual_workflow_commit"],
            "Dedicated workflow must compile its own exact checkout")
    require(provider["event"] == "push" and provider["workflow_id"] == 448439328
            and provider["workflow_path"] == ".github/workflows/relative-parameter-fredholm-validation-23c584.yml"
            and provider["branch"] == "codex/23c584-parameter-fredholm-validation",
            "Wrong dedicated producer workflow")
    require(provider["artifact_name"] == "lean-checkpoint-" + str(provider["run_attempt"]),
            "Artifact does not name exact attempt")
    require(isinstance(provider["run_tag"], str) and provider["run_tag"].isdigit(),
            "Missing exact controller run tag")
    workspace = str(canonical_absolute(provider["producer_workspace_prefix"]))
    require(provider["producer_state_prefix"] == workspace + "/.lean-ci",
            "Unexpected state namespace")
    canonical_absolute(provider["native_compiler_path"])
    limits = request["bounds"]
    ceilings = {
        "downloaded_zip_bytes": 12 * 1024**3, "compressed_checkpoint_bytes": 12 * 1024**3,
        "unpacked_regular_member_bytes": 64 * 1024**3, "checkpoint_marker_bytes": 32 * 1024**2,
        "individual_metadata_json_bytes": 64 * 1024**2, "individual_full_audit_record_bytes": 64 * 1024**2,
        "individual_full_log_bytes": 256 * 1024**2, "retained_evidence_total_bytes": 512 * 1024**2,
        "diagnostic_context_total_bytes": 1024**2,
    }
    for key, ceiling in ceilings.items():
        require(type(limits.get(key)) is int and 0 < limits[key] <= ceiling,
                "Unreviewed receiver bound: " + key)
    require(provider["artifact_bytes"] <= limits["downloaded_zip_bytes"]
            and provider["checkpoint_tar_bytes"] <= limits["compressed_checkpoint_bytes"],
            "Bound artifact exceeds transport policy")
    return inventory


def logical_lines(stream, maximum):
    """Complete logical lines with exact byte spans; no diagnostic-prefix truncation."""
    offset, pending = 0, bytearray()
    while block := stream.read(65536):
        pending.extend(block)
        while True:
            end = pending.find(b"\n")
            if end < 0:
                require(len(pending) <= maximum, "Oversized complete audit line")
                break
            end += 1
            require(end <= maximum, "Oversized complete audit line")
            raw = bytes(pending[:end])
            del pending[:end]
            yield offset, offset + end, raw
            offset += end
    if pending:
        require(len(pending) <= maximum, "Oversized complete audit line")
        yield offset, offset + len(pending), bytes(pending)


def audit_events(stream, fmt, maximum):
    """Yield full JSON messages and the complete multiline Compact TYPE block."""
    tags = {fmt["row_tag"]: "declaration", fmt["origin_tag"]: "origin"}
    if fmt.get("summary_tag"):
        tags[fmt["summary_tag"]] = "summary"
    if fmt.get("type_tag"):
        tags[fmt["type_tag"]] = "type"
    pending_type = None
    for start, end, raw in logical_lines(stream, maximum):
        try:
            text = ANSI.sub("", raw.decode("utf-8")).rstrip("\r\n")
        except UnicodeError as error:
            raise VerificationError("Invalid UTF-8 in full audit log") from error
        content = INFO_PREFIX.sub("", text, count=1)
        matched = next((tag for tag in tags if content.startswith(tag + " ")), None)
        if pending_type is not None:
            if matched is None:
                require(not DIAGNOSTIC.match(text), "Diagnostic interrupted complete Compact TYPE")
                pending_type["raw"].extend(raw)
                pending_type["parts"].append(text)
                pending_type["end_byte"] = end
                require(len(pending_type["raw"]) <= maximum, "Oversized complete Compact TYPE")
                continue
            result = pending_type
            pending_type = None
            result["value"] = "\n".join(result.pop("parts"))
            result["raw_sha256"] = sha(result.pop("raw"))
            require(result["value"].strip(), "Empty Compact terminal type")
            yield result
        if matched is None:
            # Unknown or prefixed audit tags are not silently discarded.
            require(not re.match(r"RELATIVE_(?:RAW_SECTION|COMPACT_FREDHOLM|MOVING_SECTION|COMPACT_SELECTED|COMPACT_CYLINDRICAL|ACTIVE_MOVING)_", content),
                    "Unrecognized actual audit message")
            continue
        payload = content[len(matched) + 1:]
        event = {"event": tags[matched], "tag": matched, "start_byte": start,
                 "end_byte": end, "raw_sha256": sha(raw)}
        if tags[matched] == "type":
            pending_type = {**event, "raw": bytearray(raw), "parts": [payload]}
            continue
        if tags[matched] == "origin" and fmt.get("origin_encoding", "").startswith("plain"):
            match = re.fullmatch(r"(JainFirst[\w.']+): ([0-9]+)", payload)
            require(match is not None, "Malformed complete Compact origin line")
            event["value"] = {"module": match.group(1), "declarations": int(match.group(2))}
        else:
            event["value"] = decode_json(payload)
            require(isinstance(event["value"], dict), "Audit message is not a JSON object")
        yield event
    require(pending_type is None, "Truncated Compact TYPE: no following audit boundary")


def check_audit(log_path, fmt, expected, maximum):
    with Path(log_path).open("rb") as stream:
        events = list(audit_events(stream, fmt, maximum))
    declarations = [x for x in events if x["event"] == "declaration"]
    origins = [x["value"] for x in events if x["event"] == "origin"]
    summaries = [x["value"] for x in events if x["event"] == "summary"]
    type_events = [x for x in events if x["event"] == "type"]
    names = [x["value"].get("name") for x in declarations]
    require(all(isinstance(n, str) and n for n in names)
            and len(names) == len(set(names)), "Duplicate or malformed actual declaration inventory")
    require([x.get("module") for x in origins] == fmt["expected_origins"],
            "Missing, duplicate, or reordered origin inventory")
    require(len(summaries) == (1 if fmt.get("summary_tag") else 0), "Missing/duplicate audit summary")
    required = {h["name"]: h for h in expected["heads"]}
    by_name = {x["value"]["name"]: x for x in declarations}
    require(set(required) <= set(by_name), "Missing expected required head")
    observed_axioms, all_private, all_exported = set(), 0, 0
    for event in declarations:
        row = event["value"]
        require(row.get("module") in fmt["expected_origins"], "Unexpected actual declaration origin")
        require(type(row.get("private")) is bool, "Missing privacy observation")
        axioms = row.get("axioms")
        require(isinstance(axioms, list) and all(isinstance(a, str) for a in axioms)
                and len(axioms) == len(set(axioms)) and set(axioms) <= STD3,
                "Unexpected recursive axiom")
        observed_axioms.update(axioms)
        all_private += row["private"]
        if "exported" in row:
            require(type(row["exported"]) is bool, "Invalid exported observation")
            all_exported += row["exported"]
        if "required_public" in row:
            require(row["required_public"] is (row["name"] in required),
                    "Required-public inventory differs")
        if "type" in row:
            require(isinstance(row["type"], str) and row["type"].strip()
                    and "⋯" not in row["type"], "Missing/truncated full rendered type")
        if "definition_body" in row:
            require(isinstance(row["definition_body"], str) and row["definition_body"].strip()
                    and "⋯" not in row["definition_body"], "Missing/truncated full definition body")
    for origin in origins:
        rows = [e["value"] for e in declarations if e["value"]["module"] == origin["module"]]
        require(rows and origin.get("declarations") == len(rows), "Incomplete actual-origin inventory")
        for field in ("private", "exported"):
            if field in origin:
                require(origin[field] == sum(row[field] for row in rows), "Origin count differs: " + field)
        if "required_public" in origin:
            require(origin["required_public"] == sum(n in required for n in [r["name"] for r in rows]),
                    "Origin required-head count differs")
        if "allowed_axioms" in origin:
            require(set(origin["allowed_axioms"]) == STD3, "Origin axiom allowance differs")
        if "distinct_axioms" in origin:
            require(set(origin["distinct_axioms"]) == set().union(*(set(row["axioms"]) for row in rows)),
                    "Origin axiom union differs")
    if summaries:
        summary = summaries[0]
        require(summary.get("origins", summary.get("modules")) == len(origins)
                and summary.get("declarations") == len(declarations)
                and summary.get("required_public") == len(required)
                and set(summary.get("distinct_axioms", [])) == observed_axioms,
                "Audit summary does not match complete records")
        if "private" in summary:
            require(summary["private"] == all_private, "Summary private count differs")
        if "exported" in summary:
            require(summary["exported"] == all_exported, "Summary exported count differs")
        if "allowed_axioms" in summary:
            require(set(summary["allowed_axioms"]) == STD3, "Summary axiom allowance differs")
    compact = fmt["module"].endswith(".CompactAudit")
    require(len(type_events) == (1 if compact else 0), "Wrong full terminal TYPE inventory")
    contracts = []
    for name, head in required.items():
        event, row = by_name[name], by_name[name]["value"]
        require(row["module"] == fmt["required_origins"][name] and row["private"] is False,
                "Required head origin/privacy differs")
        if not compact:
            require(row.get("kind") == head["kind"] and row.get("required_public") is True,
                    "Required head kind/public marker differs")
            if "exported" in row:
                require(row["exported"] is True, "Required head is not exported")
        value = type_events[0]["value"] if compact else row.get("required_type", row.get("type"))
        require(isinstance(value, str) and value.strip(), "Missing complete required type")
        record = {"audit": fmt["module"], "head": name, "actual_origin": row["module"],
                  "expected_kind": head["kind"], "type_encoding": fmt["type_encoding"],
                  "complete_type": value, "complete_declaration_record": row,
                  "raw_span": type_events[0] if compact else {k: v for k, v in event.items() if k != "value"}}
        if compact:
            record["kind_and_visibility_attestation"] = "checks in pinned compiled CompactAudit source"
        elif "exported" not in row:
            record["visibility_attestation"] = "publicEnv check in pinned compiled auditor source"
        if fmt["module"].endswith(".MovingRegularAttachmentAudit") and head["kind"] == "definition":
            require("definition_body" in row, "Missing active-selector complete definition body")
            record["complete_definition_body"] = row["definition_body"]
        contracts.append(record)
    return {"audit": fmt["module"], "events": events, "contracts": contracts,
            "origin_count": len(origins), "declaration_count": len(declarations),
            "private_count": all_private, "axioms": sorted(observed_axioms)}


def verify_borrowed(inherited, roots, fresh, workspace):
    require(inherited.get("owned_roots") == roots and inherited.get("inputs_stable") is True
            and inherited.get("acceptance") == "dependency-progress-only",
            "Wrong or unstable inherited namespace")
    borrowed = inherited.get("borrowed")
    require(isinstance(borrowed, dict), "Missing complete borrowed-input map")
    for destination, row in borrowed.items():
        relative = inside(destination, fresh)
        source_relative = inside(row["source"], workspace + "/.lake/build/lib/lean")
        require(relative == source_relative and owned_family(relative, roots) is None,
                "Owned output family leaked into borrowed namespace")
        require(HEX64.fullmatch(row["sha256"]), "Invalid borrowed-input hash")
    return borrowed


def verify_imports(imports, roots, fresh, outputs, borrowed):
    """Owned hashes are tied to earlier exact fresh paths, never digest-only matches."""
    require(isinstance(imports, dict), "Missing complete import map")
    fresh_owned = {}
    for path, digest in imports.items():
        canonical_absolute(path)
        require(isinstance(digest, str) and HEX64.fullmatch(digest), "Invalid import digest")
        module = owned_family(path, roots)
        if module is not None:
            relative = inside(path, fresh)
            require(outputs.get("strict/" + relative) == digest,
                    "Owned import is cached, future, missing, or has different bytes: " + path)
            fresh_owned[path] = digest
        elif path.startswith(fresh + "/"):
            require(path in borrowed and borrowed[path]["sha256"] == digest,
                    "Unrecorded borrowed project import: " + path)
    return fresh_owned


# Transport/complete-receipt orchestration is appended in the next checkpoint.
# This early core intentionally has no executable entry point.
