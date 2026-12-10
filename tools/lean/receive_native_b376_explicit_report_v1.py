#!/usr/bin/env python3
"""New B376 native hosted report receiver. No network or binary publication.

Consumes an authenticated original ZIP and frozen provider/control files.
This is newly authored source, not a reconstruction of an inaccessible draft.
Emits only framed public JSON after all checks; never grants proof acceptance.
"""
import argparse
import base64
import gzip
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import tarfile
import tempfile
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
PROOF = "863f809080d7226119f55e3000227c1b39029333"
TREE = "d08bf340cd781cc349c67dfc94599eddb42b4925"
BASE = "14389c1bebb71335e2ad8bbecb51409c475c9fc8"
WORKFLOW = "7bb4aecb9016d477abb8d6e92aa46e7f5560d845"
WORKFLOW_PATH = ".github/workflows/lean-b376-explicit-cache-check.yml"
BRANCH = "codex/jain-b376-explicit-cache-check"
WORKFLOW_SHA = "b6265dc93fcecf06c008f1f80343eb14a385b027d84dda21adcd053baf39c696"
WORKFLOW_BLOB = "6e9015657356f29f5839704738ec54e1f3bd89a5"
RUN = 48449671876
RECEIVER_BRANCH = "codex/jain-b376-artifact-review"
RECEIVER_WORKFLOW = ".github/workflows/lean-b376-artifact-review.yml"
ACTION = "capped-weights--continuation-moving-track-labels"
SCHEMA = "jain-lean-checkpoint-v1"
P = "JainFirst.Unconditional.ContinuationMovingCoefficientLabels."
ROOTS = [P + n for n in ("Geometry", "NativeView", "OriginalContract", "Audit")]
ORIGINS, AUDIT = ROOTS[:3], ROOTS[3]
SOURCE = dict(zip(ROOTS, (
    "8019ed199f8f5f49b4eb74437c059a7916db884a4e8fe40f57f7c04bc18efc57",
    "f2ab5454e3ba4d4613b1cb67be76ff3cab2abcc18cad9a5065b885c62708c672",
    "8b9248244b0c6eb111b0139de2d8b69837e560ea7779d0a8ced96509fd867b09",
    "9be5b32cb5012c37be4a45549dc8821e8ffa99da02300d5deeee9d3c9c4e324a")))
CONFIG = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10"}
PUBLIC = {**{m.replace(".", "/") + ".lean": h for m, h in SOURCE.items()}, **CONFIG,
    "ci/lean/contributions/continuation-moving-labels-b376.json": "c1f0245b394e12ad5b5dffeceb23af6f592da6e91288577ea22cc4908eaa6892",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e"}
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
HEADS = "f26e48d3d981af315dd84b0c31bf0fe72e4601de267b36b24509dd758809df98"
HEADER = b"olean\x02\x01" + b"4.36.0".ljust(33, b"\0") + b"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
STD3 = ("propext", "Classical.choice", "Quot.sound")
DEPS = {ROOTS[0]: set(), ROOTS[1]: {ROOTS[0]}, ROOTS[2]: {ROOTS[1]}, AUDIT: set(ORIGINS)}
MAX_ARCHIVE, MAX_META = 64 * 1024**3, 64 * 1024**2
MAX_RETAIN, MAX_LOG, MAX_PROVIDER = 256 * 1024**2, 128 * 1024**2, 8 * 1024**2
MAX_PUBLIC, FRAME_BYTES, MAX_MEMBERS = 2 * 1024**2, 4096, 200000
STEPS = (
    "Check out the pinned proof", "Check out the actual event controller with only bootstrap inputs",
    "Install the pinned Lean toolchain",
    "Bind public source and compiler identity", "Test the unchanged build infrastructure",
    "Compute the standard compatible cache key", "Plan exactly the reviewed contribution",
    "Restore the pinned explicit checkpoint into isolated seed state", "Restore locked package sources and official mathlib cache",
    "Incremental build and all four scoped fresh checks",
    "Preserve incremental progress, including failed builds",
    "Package a standard portable checkpoint and complete logs", "Upload checkpoint and public source binding")

def need(ok, code):
    if not ok:
        raise ValueError(code)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")

def hashed(value):
    return digest(canonical(value))

def pairs(items):
    out = {}
    for k, v in items:
        need(k not in out, "DUPLICATE_JSON_KEY")
        out[k] = v
    return out

def parse(data):
    def reject(_):
        raise ValueError("NONFINITE_JSON")
    return json.loads(data, object_pairs_hook=pairs, parse_constant=reject)

def hexhash(value, n=64):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(n) + "}", value) is not None

def path_ok(value, absolute=False):
    return (isinstance(value, str) and value not in ("", ".") and "\\" not in value and "\0" not in value
            and PurePosixPath(value).is_absolute() == absolute and ".." not in PurePosixPath(value).parts
            and PurePosixPath(value).as_posix() == value)

def unique(rows, key):
    out = {}
    need(isinstance(rows, list), "ROW_LIST")
    for row in rows:
        need(isinstance(row, dict) and isinstance(row.get(key), str) and row[key] and row[key] not in out, "ROW_UNIQUE")
        out[row[key]] = row
    return out

def read_file(path, cap):
    with open(path, "rb") as f:
        need(stat.S_ISREG(os.fstat(f.fileno()).st_mode), "INPUT_REGULAR")
        data = f.read(cap + 1)
    need(len(data) <= cap, "INPUT_BOUND")
    return data

def hash_stream(f, cap, copy=None):
    h, n = hashlib.sha256(), 0
    for block in iter(lambda: f.read(1024 * 1024), b""):
        n += len(block)
        need(n <= cap, "STREAM_BOUND")
        h.update(block)
        if copy is not None:
            copy.write(block)
    return h.hexdigest(), n

def identity(value):
    need(set(value) == {"schema", "platform", "architecture", "compiler_version", "compiler_sha256", "lake_version", "configuration"}, "IDENTITY_FIELDS")
    need(value["schema"] == SCHEMA and value["platform"] == "Linux" and value["architecture"] == "x86_64", "IDENTITY_PLATFORM")
    need(value["compiler_sha256"] == COMPILER and value["configuration"] == CONFIG, "IDENTITY_PINS")
    need("4.36.0" in value["compiler_version"] and "4.36.0" in value["lake_version"], "IDENTITY_VERSION")
    return digest(json.dumps(value, sort_keys=True).encode())[:32]

def provider(run, job, artifact, args):
    need(run["id"] == RUN and run["run_attempt"] == args.attempt and run["head_sha"] == WORKFLOW
         and run["head_branch"] == BRANCH and run["event"] == "push" and run["path"] == WORKFLOW_PATH, "PROVIDER_RUN")
    need(run["repository"]["full_name"] == REPO and run["head_repository"]["full_name"] == REPO, "PROVIDER_REPO")
    need(run["status"] == "completed" and run["conclusion"] == "success", "PROVIDER_RUN_NOT_SUCCESS")
    need(job["id"] == args.job_id and job["run_id"] == RUN and job["run_attempt"] == args.attempt
         and job["name"] == "pinned-proof" and job["status"] == "completed" and job["conclusion"] == "success", "PROVIDER_JOB")
    for name in STEPS:
        rows = [r for r in job["steps"] if r["name"] == name]
        need(len(rows) == 1 and rows[0]["status"] == "completed" and rows[0]["conclusion"] == "success", "PROVIDER_STEP")
    need(artifact["id"] == args.artifact_id and artifact["name"] == "lean-checkpoint-" + str(args.attempt)
         and artifact["expired"] is False, "PROVIDER_ARTIFACT")
    need(isinstance(artifact.get("expires_at"), str) and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]+)?Z", artifact["expires_at"]), "ARTIFACT_EXPIRATION")
    owner = artifact["workflow_run"]
    need(owner["id"] == RUN and owner["head_sha"] == WORKFLOW and owner["repository_id"] == run["repository"]["id"]
         and owner["head_repository_id"] == run["head_repository"]["id"], "PROVIDER_ARTIFACT_ORIGIN")
    need(artifact["archive_download_url"] == "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + str(args.artifact_id) + "/zip", "PROVIDER_ARTIFACT_URL")

def context_check(value, args):
    need(set(value) == {"schema", "proof_commit", "proof_tree", "public_file_sha256", "compiler_sha256", "compiler_version",
                       "repository", "workflow_commit", "workflow_ref", "workflow_definition_commit", "run_id", "run_attempt", "acceptance"}, "CONTEXT_FIELDS")
    need(value["schema"] == "jain-b376-pinned-hosted-context/v1" and value["proof_commit"] == PROOF
         and value["proof_tree"] == TREE and value["repository"] == REPO, "CONTEXT_PROOF")
    need(value["workflow_commit"] == WORKFLOW and value["workflow_definition_commit"] == WORKFLOW
         and value["workflow_ref"] == REPO + "/" + WORKFLOW_PATH + "@refs/heads/" + BRANCH, "CONTEXT_WORKFLOW")
    need(value["run_id"] == RUN and value["run_attempt"] == args.attempt and value["public_file_sha256"] == PUBLIC
         and value["compiler_sha256"] == COMPILER, "CONTEXT_PINS")
    need(value["acceptance"] == "Compiler evidence only; independent contract and exhaustive audit review required", "CONTEXT_ACCEPTANCE")

def checkpoint(spool, args, context):
    kept, sizes, seen, retained, last_end = {}, {}, set(), 0, 0
    with tarfile.open(fileobj=spool, mode="r:") as tar:
        marker = None
        for item in tar:
            need(item.isreg() and not item.issparse() and item.type in (tarfile.REGTYPE, tarfile.AREGTYPE)
                 and path_ok(item.name) and item.name not in seen and 0 <= item.size <= MAX_ARCHIVE, "TAR_MEMBER")
            need(len(seen) < MAX_MEMBERS, "TAR_MEMBER_COUNT")
            need(item.offset >= ((last_end + 511) // 512) * 512 and item.offset_data >= item.offset + 512, "TAR_MEMBER_OFFSETS")
            seen.add(item.name)
            if marker is None:
                need(item.name == "checkpoint.json" and item.size <= MAX_META, "TAR_FIRST")
                data = tar.extractfile(item).read(MAX_META + 1)
                need(len(data) == item.size, "TAR_MARKER_SIZE")
                marker = parse(data)
                need(set(marker) == {"schema", "identity", "files_sha256", "created_unix", "acceptance", "source_commit", "producer"}
                     and marker["schema"] == SCHEMA and marker["source_commit"] == PROOF
                     and marker["acceptance"] == "cache-and-progress-only", "MARKER_FIELDS")
                abi = identity(marker["identity"])
                need(marker["identity"]["compiler_version"] == context["compiler_version"], "MARKER_COMPILER")
                need(marker["producer"] == {"GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ID": str(RUN),
                     "GITHUB_RUN_ATTEMPT": str(args.attempt), "GITHUB_WORKFLOW_SHA": WORKFLOW,
                     "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": WORKFLOW}, "MARKER_PRODUCER")
                inventory = marker["files_sha256"]
                need(isinstance(inventory, dict) and 0 < len(inventory) < MAX_MEMBERS
                     and all(path_ok(p) and hexhash(h) for p, h in inventory.items()), "MARKER_INVENTORY")
                ids = {p.split("/")[1] for p in inventory if p.startswith("runs/")}
                need(len(ids) == 1 and re.fullmatch("[0-9]+", next(iter(ids))), "INTERNAL_RUN")
                root = "runs/" + next(iter(ids)) + "/"
                selected = {root + p for p in ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json", "logs/incremental.log", "logs/fresh-driver.log")}
                selected.update(root + "logs/" + m + ".log" for m in ROOTS)
                selected.update(root + "strict/" + m.replace(".", "/") + f for m in ROOTS for f in FACETS)
                need({p for p in inventory if p.startswith(root)} == selected
                     and all(p.startswith(root) or p.startswith("cache/" + abi + "/") for p in inventory)
                     and any(p.startswith("cache/" + abi + "/") for p in inventory), "PACKET_SCOPE")
                kept[item.name] = data
                retained += len(data)
            else:
                need(item.name in inventory, "TAR_EXTRA")
                stream = tar.extractfile(item)
                if item.name in selected:
                    cap = MAX_LOG if "/logs/" in item.name else MAX_META
                    need(item.size <= cap, "RETAINED_MEMBER_BOUND")
                    data = stream.read(cap + 1)
                    actual, n = digest(data), len(data)
                    kept[item.name] = data
                    retained += n
                    need(retained <= MAX_RETAIN, "RETAINED_TOTAL_BOUND")
                else:
                    actual, n = hash_stream(stream, item.size)
                need(n == item.size and actual == inventory[item.name], "TAR_MEMBER_HASH")
                sizes[item.name] = n
            # Use the validated member, never the parser's post-stop cursor.
            last_end = item.offset_data + item.size
    need(marker is not None and seen == set(inventory) | {"checkpoint.json"}, "TAR_INCOMPLETE")
    spool.seek(0, 2)
    total = spool.tell()
    aligned = ((last_end + 511) // 512) * 512
    need(total >= aligned + 1024 and total % 512 == 0, "TAR_END_BLOCKS")
    spool.seek(last_end)
    for block in iter(lambda: spool.read(1024 * 1024), b""):
        need(not block.strip(b"\0"), "TAR_NONZERO_TAIL")
    return marker, root, kept, sizes, total

def natural(value):
    return type(value) is int and value >= 0

def rendered(value):
    return isinstance(value, str) and bool(value.strip()) and "⋯" not in value

def audit_check(data, expected):
    need(set(expected) == {"origins", "required", "allowed_axioms"} and expected["origins"] == ORIGINS
         and expected["allowed_axioms"] == list(STD3), "EXPECTED_SCOPE")
    required = unique(expected["required"], "name")
    need(len(required) == 34 and sum(r["kind"] == "theorem" for r in required.values()) == 25
         and sum(r["kind"] == "definition" for r in required.values()) == 9, "EXPECTED_COUNTS")
    rows = {k: [] for k in ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")}
    ordered = []
    prefix = "CONTINUATION_MOVING_LABELS_"
    for number, line in enumerate(data.decode("utf-8").splitlines(), 1):
        if prefix not in line:
            continue
        tag, separator, raw = line.split(prefix, 1)[1].partition(" ")
        need(separator and tag in rows and len(ordered) < 100000, "AUDIT_MARKER")
        value = parse(raw)
        rows[tag].append(value)
        ordered.append({"category": tag, "content": value, "log_line": number,
                        "raw_json_sha256": digest(raw.encode("utf-8"))})
    public, contracts = unique(rows["PUBLIC"], "name"), unique(rows["CONTRACT"], "name")
    declarations, origins = unique(rows["AXIOMS"], "name"), unique(rows["ORIGIN"], "module")
    need(set(public) == set(required) and set(origins) == set(ORIGINS) and len(rows["TOTAL"]) == 1, "AUDIT_SCOPE")
    need(set(contracts) == {n for n, r in required.items() if r["kind"] == "definition"}, "AUDIT_BODIES")
    for name, row in public.items():
        need(set(row) == {"name", "module", "kind", "level_parameters", "type_fingerprint", "type"}, "PUBLIC_FIELDS")
        need(row["module"] == required[name]["origin"] and row["kind"] == required[name]["kind"]
             and rendered(row["type"]) and natural(row["type_fingerprint"]), "PUBLIC_TYPE")
        levels = row["level_parameters"]
        need(isinstance(levels, list) and all(isinstance(v, str) for v in levels) and len(levels) == len(set(levels)), "PUBLIC_LEVELS")
    for name, row in contracts.items():
        need(set(row) == {"name", "module", "body_fingerprint", "body"} and row["module"] == required[name]["origin"]
             and rendered(row["body"]) and natural(row["body_fingerprint"]), "CONTRACT_BODY")
    kinds = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
    for name, row in declarations.items():
        need(set(row) == {"name", "module", "kind", "private", "exported", "required_public", "type_fingerprint", "type", "axioms"}, "AXIOM_FIELDS")
        need(row["module"] in ORIGINS and row["kind"] in kinds and rendered(row["type"])
             and natural(row["type_fingerprint"]), "ORIGIN_TYPE")
        need(all(type(row[k]) is bool for k in ("private", "exported", "required_public"))
             and row["required_public"] == (name in required), "ORIGIN_VISIBILITY")
        axioms = row["axioms"]
        need(isinstance(axioms, list) and all(isinstance(a, str) for a in axioms)
             and len(axioms) == len(set(axioms)) and set(axioms) <= set(STD3), "RECURSIVE_AXIOMS")
        if name in public:
            need(all(row[k] == public[name][k] for k in ("module", "kind", "type_fingerprint", "type"))
                 and row["exported"] is True and row["private"] is False, "PUBLIC_ORIGIN_LINK")
    need(set(public) <= set(declarations), "PUBLIC_MISSING_FROM_EXHAUSTIVE")
    def counts(items, selected):
        return {"declarations": len(items), "private": sum(r["private"] for r in items),
                "exported": sum(r["exported"] for r in items), "required_public": len(selected),
                "required_theorems": sum(r["kind"] == "theorem" for r in selected),
                "required_definitions": sum(r["kind"] == "definition" for r in selected),
                "required_inductives": sum(r["kind"] == "inductive" for r in selected)}
    for module, summary in origins.items():
        items = [r for r in declarations.values() if r["module"] == module]
        selected = [r for r in required.values() if r["origin"] == module]
        want = counts(items, selected)
        union = set().union(*(set(r["axioms"]) for r in items))
        need(items and set(summary) == set(want) | {"module", "distinct_axioms"}
             and all(type(summary[k]) is int and summary[k] == v for k, v in want.items()), "ORIGIN_COUNTS")
        need(isinstance(summary["distinct_axioms"], list) and len(summary["distinct_axioms"]) == len(union)
             and set(summary["distinct_axioms"]) == union, "ORIGIN_AXIOM_UNION")
    total = rows["TOTAL"][0]
    want = counts(list(declarations.values()), list(required.values()))
    want["modules"] = 3
    union = set().union(*(set(r["axioms"]) for r in declarations.values()))
    need(set(total) == set(want) | {"allowed_axioms", "distinct_axioms"}
         and all(type(total[k]) is int and total[k] == v for k, v in want.items()), "AUDIT_TOTAL")
    need(total["allowed_axioms"] == list(STD3) and isinstance(total["distinct_axioms"], list)
         and len(total["distinct_axioms"]) == len(union) and set(total["distinct_axioms"]) == union, "AUDIT_TOTAL_AXIOMS")
    for text in strings(ordered):
        need(not candidates(text.encode("utf-8")), "AUDIT_CONTENT_WITHHELD")
    return {"total": total, "log_sha256": digest(data), "complete_rows_sha256": hashed(ordered),
            "complete_rows": len(ordered), "expected_heads_sha256": HEADS,
            "definition_bodies": len(contracts), "mathematical_review": "pending"}, ordered

def strict_check(marker, root, kept, sizes):
    get = lambda name: parse(kept[root + name])
    plan, summary = get("plan.json"), get("summary.json")
    results, inherited = get("strict-results.json"), get("strict-inherited.json")
    need(set(plan) == {"schema", "action", "base", "comparison_base", "source_commit", "roots", "audits", "whole_project", "source_sha256", "changed_paths"}
         and plan["schema"] == SCHEMA and plan["action"] == ACTION and plan["base"] == BASE and plan["comparison_base"] == BASE
         and plan["source_commit"] == PROOF and plan["roots"] == sorted(ROOTS) and plan["audits"] == [AUDIT]
         and plan["whole_project"] is False and plan["source_sha256"] == SOURCE, "PLAN_BINDING")
    need(isinstance(plan["changed_paths"], list) and all(path_ok(p) for p in plan["changed_paths"])
         and len(plan["changed_paths"]) == len(set(plan["changed_paths"])), "PLAN_CHANGED_PATHS")
    need(summary["schema"] == SCHEMA and summary["identity"] == marker["identity"] and summary["plan"] == plan
         and summary["status"] == "strict-roots-passed-review-required" and type(summary["exit_code"]) is int
         and summary["exit_code"] == 0 and summary["acceptance"] == "none", "COMMON_SUMMARY")
    for key in ("started_unix", "finished_unix", "elapsed_seconds"):
        need(type(summary[key]) in (int, float) and math.isfinite(summary[key]) and summary[key] >= 0, "SUMMARY_TIME")
    need(summary["finished_unix"] >= summary["started_unix"] and type(marker["created_unix"]) in (int, float)
         and math.isfinite(marker["created_unix"]) and marker["created_unix"] >= summary["finished_unix"], "PACK_AFTER_COMMON_RUN")
    need(set(results) == {"records", "audits", "acceptance"} and results["audits"] == [AUDIT]
         and results["acceptance"] == "compiler-results-only-independent-audit-review-required", "STRICT_SEMANTICS")
    records = results["records"]
    need(len(records) == 4 and set(unique(records, "module")) == set(ROOTS), "STRICT_ROOTS")
    need(set(inherited) == {"owned_roots", "borrowed", "inputs_stable", "acceptance"}
         and inherited["owned_roots"] == plan["roots"] and inherited["inputs_stable"] is True
         and inherited["acceptance"] == "dependency-progress-only", "INHERITED_SEMANTICS")
    first = records[0]["compiler_command"]
    suffix = "/" + records[0]["module"].replace(".", "/") + ".lean"
    need(isinstance(first, list) and len(first) == 9 and isinstance(first[-1], str) and first[-1].endswith(suffix), "FIRST_COMMAND")
    checkout = first[-1][:-len(suffix)]
    need(path_ok(checkout, True), "CHECKOUT_PATH")
    fresh, built = checkout + "/.lean-ci/" + root + "strict/", checkout + "/.lake/build/lib/lean/"
    stems = {m: m.replace(".", "/") for m in ROOTS}
    borrowed = inherited["borrowed"]
    need(isinstance(borrowed, dict) and borrowed, "BORROWED_EMPTY")
    for target, row in borrowed.items():
        need(path_ok(target, True) and target.startswith(fresh) and isinstance(row, dict)
             and set(row) == {"source", "sha256"} and hexhash(row["sha256"]), "BORROWED_ROW")
        relative = target[len(fresh):]
        need(path_ok(relative) and (relative.startswith("JainFirst/") or relative.startswith("JainFirst."))
             and row["source"] == built + relative, "BORROWED_SOURCE")
        need(not any(relative.startswith(stem + ".") for stem in stems.values()), "BORROWED_OWNED_LEAK")
    abi, inventory, completed, outputs, summaries = identity(marker["identity"]), marker["files_sha256"], set(), {}, []
    for r in records:
        module, stem = r["module"], stems[r["module"]]
        need(set(r) == {"module", "status", "exit_code", "command", "compiler_command", "compiler_sha256", "source_sha256",
                        "imports_sha256", "inputs_stable", "started_unix", "elapsed_seconds", "log_sha256", "outputs_sha256"}, "STRICT_FIELDS")
        need(DEPS[module] <= completed and r["status"] == "passed" and type(r["exit_code"]) is int and r["exit_code"] == 0
             and r["inputs_stable"] is True and r["compiler_sha256"] == COMPILER and r["source_sha256"] == SOURCE[module], "STRICT_PASS")
        command = r["compiler_command"]
        need(isinstance(command, list) and len(command) == 9 and path_ok(command[0], True)
             and command[0].endswith("/bin/lean") and command[0] == first[0], "STRICT_COMPILER")
        tail = ["-DwarningAsError=true", "-j1", "-M10000", "-o", fresh + stem + ".olean",
                "-i", fresh + stem + ".ilean", checkout + "/" + stem + ".lean"]
        need(command[1:] == tail and r["command"] == [checkout + "/.lean-ci/toolchains/" + abi + "/bin/lean", *tail], "STRICT_COMMAND")
        for key in ("started_unix", "elapsed_seconds"):
            need(type(r[key]) in (int, float) and math.isfinite(r[key]) and r[key] >= 0, "STRICT_TIME")
        need(summary["started_unix"] <= r["started_unix"] and r["started_unix"] + r["elapsed_seconds"] <= summary["finished_unix"], "STRICT_INTERVAL")
        want = {"strict/" + stem + f for f in FACETS}
        need(set(r["outputs_sha256"]) == want, "STRICT_FACETS")
        for name, h in r["outputs_sha256"].items():
            need(hexhash(h) and inventory[root + name] == h and sizes[root + name] > 0, "STRICT_OUTPUT_HASH")
            outputs[name.removeprefix("strict/")] = {"sha256": h, "bytes": sizes[root + name]}
        need(r["log_sha256"] == inventory[root + "logs/" + module + ".log"], "STRICT_LOG")
        imports = r["imports_sha256"]
        need(isinstance(imports, dict) and imports, "STRICT_IMPORTS")
        classes = {"fresh_owned": 0, "borrowed_project": 0, "native_package": 0, "official_runtime": 0}
        compiler_lib, overlay_lib = command[0][:-len("bin/lean")] + "lib/lean/", checkout + "/.lean-ci/toolchains/" + abi + "/lib/lean/"
        for path, h in imports.items():
            need(path_ok(path, True) and hexhash(h), "IMPORT_ROW")
            matches = [m for m, s in stems.items() if any(path.endswith("/" + s + f) for f in FACETS)]
            if matches:
                need(matches[0] in completed and path.startswith(fresh)
                     and inventory.get(root + "strict/" + path[len(fresh):]) == h, "OWNED_IMPORT_LINK")
                classes["fresh_owned"] += 1
            elif path.startswith(fresh):
                need(path in borrowed and borrowed[path]["sha256"] == h, "BORROWED_IMPORT_LINK")
                classes["borrowed_project"] += 1
            else:
                need(not any(p == "JainFirst" or p.startswith("JainFirst.") for p in PurePosixPath(path).parts), "PROJECT_IMPORT_OUTSIDE_FRESH")
                if path.startswith(compiler_lib) or path.startswith(overlay_lib):
                    classes["official_runtime"] += 1
                elif path.startswith(checkout + "/.lake/packages/"):
                    parts = PurePosixPath(path[len(checkout + "/.lake/packages/"):]).parts
                    need(len(parts) >= 6 and parts[1:5] == (".lake", "build", "lib", "lean"), "PACKAGE_IMPORT_SHAPE")
                    classes["native_package"] += 1
                else:
                    raise ValueError("IMPORT_OUTSIDE_NATIVE_ROOTS")
        for dependency in DEPS[module]:
            for f in FACETS:
                need(imports.get(fresh + stems[dependency] + f) == inventory[root + "strict/" + stems[dependency] + f], "DIRECT_OWNED_DEPENDENCY")
        summaries.append({"module": module, "source_sha256": SOURCE[module], "log_sha256": r["log_sha256"],
                          "imports": len(imports), "imports_sha256": hashed(imports), "import_classes": classes, "inputs_stable": True})
        completed.add(module)
    need({p for p in inventory if p.startswith(root + "strict/")} == {root + "strict/" + p for p in outputs} and len(outputs) == 24, "EXACT_24_FACETS")
    raw = {name.removeprefix(root): inventory[name] for name in kept if name.startswith(root) and "/strict/" not in name}
    return {"roots": summaries, "fresh_output_count": 24, "fresh_outputs": outputs,
            "raw_record_sha256": raw, "borrowed_entries": len(borrowed), "borrowed_inventory_sha256": hashed(borrowed),
            "local_invocation_or_qualification_fabricated": False,
            "native_provenance": "Complete hashed standard native cache, pinned ABI/source/config/compiler, authenticated successful native Lake restore/build, and actual stable import/borrowed records.",
            "independent_external_input_byte_replay": False,
            "native_cache_module_mapping_invented": False}

PATTERNS = (
    ("absolute_path", rb"(?<![A-Za-z0-9_.])/(?:[^\x00-\x20\x7f/]{1,255}/){1,8}[^\x00-\x20\x7f/]{1,255}"),
    ("file_uri", rb"file://[^\x00-\x20\x7f]{1,512}"),
    ("unc_path", rb"\\\\[^\x00-\x20\x7f\\]{1,255}\\[^\x00-\x20\x7f\\]{1,255}"),
    ("environment_assignment", rb"(?:PATH|HOME|LD_LIBRARY_PATH|GITHUB_TOKEN|GH_TOKEN|AWS_[A-Z_]+)[ \t]*="),
    ("credential_assignment", rb"(?i)(?:authorization|password|secret|api[_-]?key|access[_-]?token)[ \t]*[:=][ \t]*[^\x00-\x20]{1,256}"),
    ("credential_token", rb"(?:gh[pousr]_[A-Za-z0-9_]{20,255}|github_pat_[A-Za-z0-9_]{20,255}|AKIA[A-Z0-9]{16})"))
DRIVE = re.compile(rb"[A-Za-z]:[/\\]")

def candidates(data, compact=False):
    out = []
    for kind, expression in PATTERNS:
        for match in re.finditer(expression, data):
            need(len(out) < 10000, "INSPECTION_CANDIDATE_BOUND")
            out.append({"kind": kind, "offset": match.start(), "bytes": len(match[0]),
                        "sha256": digest(match[0]), "classification": "withhold-unclassified"})
    for match in DRIVE.finditer(data):
        need(len(out) < 10000, "INSPECTION_DRIVE_BOUND")
        pos, label = match.start(), "withhold-unclassified"
        if compact and pos % 8 == 0 and pos + 8 <= len(data) and data[pos + 3] < 32:
            base = int.from_bytes(data[80:88], "little")
            word = int.from_bytes(data[pos:pos + 8], "little")
            if base <= word < base + len(data):
                label = "aligned-compact-pointer-candidate-review-required"
        out.append({"kind": "raw_drive_prefix", "offset": pos, "bytes": 3,
                    "sha256": digest(match[0]), "classification": label})
    return out

def strings(value):
    stack, count = [value], 0
    while stack:
        item = stack.pop()
        if isinstance(item, dict):
            stack.extend(item.keys())
            stack.extend(item.values())
        elif isinstance(item, list):
            stack.extend(item)
        elif isinstance(item, str):
            count += 1
            need(count <= 200000, "STRING_COUNT_BOUND")
            yield item
        elif type(item) is float:
            need(math.isfinite(item), "JSON_NUMBER_RANGE")
        else:
            need(item is None or type(item) in (int, bool), "JSON_VALUE_TYPE")

def inspect_facets(root, kept):
    result = []
    for module in ROOTS:
        for facet in FACETS:
            data = kept[root + "strict/" + module.replace(".", "/") + facet]
            json_count, json_hash, json_found = 0, hashlib.sha256(), []
            if facet == ".ilean":
                value = parse(data)
                need(set(value) == {"decls", "directImports", "module", "references", "version"}
                     and value["module"] == module and type(value["version"]) is int and value["version"] == 5, "ILEAN_SCHEMA")
                for text in strings(value):
                    encoded = text.encode("utf-8")
                    json_hash.update(len(encoded).to_bytes(8, "big") + encoded)
                    json_count += 1
                    for candidate in candidates(encoded):
                        need(len(json_found) < 10000, "JSON_INSPECTION_BOUND")
                        json_found.append({"json_string_index": json_count, **candidate})
            else:
                need(len(data) > 88 and data[:80] == HEADER, "COMPACT_HEADER")
            ascii_count, ascii_hash = 0, hashlib.sha256()
            for match in re.finditer(rb"[\x20-\x7e]{4,}", data):
                ascii_count += 1
                need(ascii_count <= 200000, "PRINTABLE_COUNT_BOUND")
                ascii_hash.update(len(match[0]).to_bytes(8, "big") + match[0])
            found = candidates(data, facet != ".ilean")
            result.append({"module": module, "facet": facet, "sha256": digest(data), "bytes": len(data),
                "format_checked": "ilean-v5" if facet == ".ilean" else "official-80-byte-identity-prefix",
                "ascii_strings": ascii_count, "ascii_strings_sha256": ascii_hash.hexdigest(),
                "json_strings_and_keys": json_count, "json_strings_and_keys_sha256": json_hash.hexdigest(),
                "candidate_matches": found, "decoded_json_candidate_matches": json_found,
                "decoded_json_offset_basis": "Each candidate offset is within the numbered decoded UTF-8 string or key.",
                "no_candidates_in_defined_scan": not found and not json_found,
                "standard_compaction_address_metadata": facet != ".ilean",
                "absence_of_private_data_proved": False, "binary_emission_authorized": False})
    return result

def emit(value):
    for text in strings(value):
        need(not candidates(text.encode("utf-8")), "PUBLIC_REPORT_CONTENT_WITHHELD")
    payload = canonical(value)
    need(len(payload) <= MAX_PUBLIC, "COMPLETE_PUBLIC_PAYLOAD_BOUND")
    total = (len(payload) + FRAME_BYTES - 1) // FRAME_BYTES
    header = {"schema": "jain-b376-report-frames/v1", "payload_encoding": "canonical-ascii-json",
              "payload_sha256": digest(payload), "payload_bytes": len(payload), "frames": total,
              "producer_run": RUN, "receiver_sha256": value["receiver"]["source_sha256"]}
    print("B376_REPORT_BEGIN " + canonical(header).decode("ascii").rstrip("\n"))
    for number in range(total):
        block = payload[number * FRAME_BYTES:(number + 1) * FRAME_BYTES]
        frame = {"payload_sha256": header["payload_sha256"], "number": number, "frames": total,
                 "offset": number * FRAME_BYTES, "bytes": len(block), "sha256": digest(block),
                 "base64": base64.b64encode(block).decode("ascii")}
        print("B376_REPORT_FRAME " + canonical(frame).decode("ascii").rstrip("\n"))
    print("B376_REPORT_END " + canonical(header).decode("ascii").rstrip("\n"))

def main():
    parser = argparse.ArgumentParser(prog="b376-report-receiver")
    for key in ("artifact-zip", "run-json", "job-json", "artifact-json", "workflow-yaml", "expected-heads-json"):
        parser.add_argument("--" + key, required=True, type=Path)
    for key in ("attempt", "job-id", "artifact-id"):
        parser.add_argument("--" + key, required=True, type=int)
    for key in ("artifact-sha256", "reviewed-source-sha256", "receiver-commit"):
        parser.add_argument("--" + key, required=True)
    args = parser.parse_args()
    need(all(getattr(args, k) > 0 for k in ("attempt", "job_id", "artifact_id"))
         and hexhash(args.artifact_sha256) and hexhash(args.reviewed_source_sha256)
         and hexhash(args.receiver_commit, 40), "CALLER_IDENTITIES")
    own = read_file(Path(__file__), 1024 * 1024)
    need(digest(own) == args.reviewed_source_sha256, "REVIEWED_RECEIVER_SOURCE")
    env = {k: os.environ.get(k, "") for k in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME", "GITHUB_REF", "GITHUB_WORKFLOW_REF")}
    need(env["GITHUB_REPOSITORY"] == REPO and env["GITHUB_SHA"] == args.receiver_commit
         and env["GITHUB_WORKFLOW_SHA"] == args.receiver_commit and env["GITHUB_RUN_ID"].isdigit()
         and env["GITHUB_RUN_ATTEMPT"].isdigit() and env["GITHUB_EVENT_NAME"] == "push"
         and env["GITHUB_REF"] == "refs/heads/" + RECEIVER_BRANCH
         and env["GITHUB_WORKFLOW_REF"] == REPO + "/" + RECEIVER_WORKFLOW + "@refs/heads/" + RECEIVER_BRANCH, "RECEIVER_PROVIDER_CONTEXT")
    raw = {k: read_file(getattr(args, k + "_json"), MAX_PROVIDER) for k in ("run", "job", "artifact")}
    run, job, artifact = (parse(raw[k]) for k in ("run", "job", "artifact"))
    provider(run, job, artifact, args)
    workflow = read_file(args.workflow_yaml, 65536)
    need(digest(workflow) == WORKFLOW_SHA and hashlib.sha1(b"blob " + str(len(workflow)).encode() + b"\0" + workflow).hexdigest() == WORKFLOW_BLOB, "REVIEWED_PRODUCER_WORKFLOW")
    expected_bytes = read_file(args.expected_heads_json, 65536)
    need(digest(expected_bytes) == HEADS, "EXPECTED_HEADS_BYTES")
    with open(args.artifact_zip, "rb") as original:
        before = os.fstat(original.fileno())
        need(stat.S_ISREG(before.st_mode), "ZIP_REGULAR")
        zip_hash, zip_size = hash_stream(original, MAX_ARCHIVE)
        need(zip_hash == args.artifact_sha256 and zip_size == artifact["size_in_bytes"], "ZIP_AUTHENTICATED_IDENTITY")
        declared = artifact.get("digest")
        need(declared is None or declared == "sha256:" + zip_hash, "ZIP_PROVIDER_DIGEST")
        original.seek(0)
        with zipfile.ZipFile(original) as z:
            entries = z.infolist()
            need(len(entries) == 3 and {i.filename for i in entries} == {"checkpoint.tar.gz", "checkpoint.sha256", "verification-context.json"}, "ZIP_SCOPE")
            for entry in entries:
                need(not entry.is_dir() and not entry.flag_bits & 1 and stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG)
                     and 0 <= entry.file_size <= MAX_ARCHIVE, "ZIP_MEMBER")
            need(z.getinfo("checkpoint.sha256").file_size <= 1024 and z.getinfo("verification-context.json").file_size <= 65536, "ZIP_SMALL_MEMBER_BOUND")
            checksum, context_bytes = z.read("checkpoint.sha256"), z.read("verification-context.json")
            match = re.fullmatch(rb"([0-9a-f]{64}) [ *]checkpoint\.tar\.gz\n?", checksum)
            need(match is not None, "INNER_CHECKSUM_FORMAT")
            context = parse(context_bytes)
            context_check(context, args)
            with z.open("checkpoint.tar.gz") as inner:
                inner_hash, inner_size = hash_stream(inner, MAX_ARCHIVE)
            need(inner_hash == match[1].decode("ascii"), "INNER_COMPLETE_HASH")
            with tempfile.TemporaryFile(mode="w+b") as spool:
                with z.open("checkpoint.tar.gz") as inner, gzip.GzipFile(fileobj=inner, mode="rb") as decoded:
                    decoded_hash, decoded_size = hash_stream(decoded, MAX_ARCHIVE, spool)
                spool.flush()
                spool.seek(0)
                marker, root, kept, sizes, checked_size = checkpoint(spool, args, context)
                need(checked_size == decoded_size, "DECODED_TAR_SIZE")
        after = os.fstat(original.fileno())
        need(all(getattr(before, k) == getattr(after, k) for k in ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")), "ZIP_CHANGED")
    strict = strict_check(marker, root, kept, sizes)
    audit, mathematical_rows = audit_check(kept[root + "logs/" + AUDIT + ".log"], parse(expected_bytes))
    inspection = inspect_facets(root, kept)
    need(digest(read_file(Path(__file__), 1024 * 1024)) == args.reviewed_source_sha256, "RECEIVER_SOURCE_CHANGED")
    report = {
        "schema": "jain-b376-native-hosted-report/v1", "stage": "report-only", "accepted": False,
        "action": ACTION, "action_status": "Open", "publication_authorized": False,
        "receiver": {"source_sha256": args.reviewed_source_sha256, "commit": args.receiver_commit, "workflow_path": RECEIVER_WORKFLOW, "branch": RECEIVER_BRANCH,
                     "run_id": int(env["GITHUB_RUN_ID"]), "run_attempt": int(env["GITHUB_RUN_ATTEMPT"])},
        "producer": {"repository": REPO, "proof_commit": PROOF, "proof_tree": TREE, "workflow_commit": WORKFLOW,
                     "workflow_path": WORKFLOW_PATH, "workflow_sha256": WORKFLOW_SHA, "run_id": RUN,
                     "run_attempt": args.attempt, "job_id": args.job_id, "artifact_id": args.artifact_id,
                     "artifact_provider_digest": declared, "artifact_expired": artifact["expired"],
                     "artifact_expires_at": artifact["expires_at"],
                     "provider_response_sha256": {k: digest(v) for k, v in raw.items()}},
        "transport": {"original_zip_sha256": zip_hash, "original_zip_bytes": zip_size,
                      "inner_gzip_sha256": inner_hash, "inner_gzip_bytes": inner_size,
                      "decoded_tar_sha256": decoded_hash, "decoded_tar_bytes": decoded_size,
                      "checkpoint_marker_sha256": digest(kept["checkpoint.json"]),
                      "verification_context_sha256": digest(context_bytes),
                      "complete_inventory_sha256": hashed(marker["files_sha256"]),
                      "verified_payload_members": len(sizes), "zero_tail_checked": True},
        "identity": marker["identity"], "public_source_sha256": PUBLIC, "strict": strict,
        "audit": audit, "mathematical_rows": mathematical_rows, "facet_inspection": inspection,
        "native_cache": {"members": sum(p.startswith("cache/") for p in sizes),
                         "bytes": sum(n for p, n in sizes.items() if p.startswith("cache/")),
                         "all_inventoried_member_bytes_hashed": True, "native_recipe_replay_performed_here": False},
        "limits": [
            "The output allowlist contains public provenance, mathematical rows, digest bindings and inspection findings; raw receipts and process-environment/resource records are omitted.",
            "Every mathematical row value is preserved; JSON formatting is canonicalized and raw-row/log hashes remain bound.",
            "All 24 facets were checked in memory; candidate matches are represented only by kind, offset, length, digest and classification.",
            "Defined content screens and format checks do not prove absence of private data; independent concrete disclosure review remains pending.",
            "Native Lake producer provenance is distinct from an independent local per-module source/runtime qualification replay.",
            "Provider authentication, complete type/body/original-contract review and final publication/integration review remain separate.",
            "The original producer artifact is required for raw replay; this report is neither a restorable checkpoint nor proof acceptance.",
            "The producer artifact has a provider expiration date; this report does not claim durable preservation of its binary bodies."]}
    emit(report)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        code = str(error)
        if re.fullmatch("[A-Z0-9_]{1,80}", code) is None:
            code = "INPUT_OR_RUNTIME_ERROR"
        print("B376_REPORT_REFUSED " + json.dumps({"accepted": False, "check": code}, sort_keys=True))
        sys.exit(1)
