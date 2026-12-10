#!/usr/bin/env python3
"""Offline exact-path import joins for reviewed 110-root receiver output.

This is a diagnostic relational audit, not a new artifact-admission policy.
It does not accept a proof, a cached source recipe, or an external qualification.
Original metadata and bodies are read only. No compiler, network, or archive work.
"""
from __future__ import annotations

import argparse
from collections import Counter
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys

SCHEMA = "jain-440d-import-facet-joins/v1"
RECEIVER_SHA256 = "963eac162777b8fa7af381b612fde3d1546cfce7edc5b3bbdd6b546059420162"
PRODUCER_SOURCE = {
    "commit": "d96f50ea89b6ca27d04ab234fdf81bcfe17abf34",
    "ci.py": {"git_blob": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
              "sha256": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"},
    "lean_gate.py": {"git_blob": "6ca3bf0ddf9629f721a4c1c494534d33da641d4b",
                    "sha256": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e"},
}
FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
ROOT_COUNT = 110
MIB = 1024 * 1024
MAX_JSON = 64 * MIB
MAX_INPUT_TOTAL = 256 * MIB
MAX_REPORT = 256 * MIB
MAX_ITEMS = 300000
MAX_IMPORTS = 250000
HEX = re.compile(r"[0-9a-f]{64}\Z")
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")


class InvalidInput(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidInput(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def reject_constant(value):
    raise InvalidInput("Non-JSON numeric constant: " + value)


def decode(raw):
    require(len(raw) <= MAX_JSON, "JSON byte bound exceeded")
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                          parse_int=int, parse_float=Decimal,
                          parse_constant=reject_constant)
    except (UnicodeError, json.JSONDecodeError, RecursionError) as error:
        raise InvalidInput("Invalid UTF-8/JSON structure") from error


def canonical(path, absolute):
    if not isinstance(path, str) or not 0 < len(path) <= 8192:
        return False
    if any(ord(c) < 32 or ord(c) == 127 for c in path) or "\\" in path:
        return False
    if path.startswith("/") != absolute or path.startswith("//") or path.endswith("/"):
        return False
    parts = path.split("/")[1:] if absolute else path.split("/")
    return bool(parts) and all(p and p not in (".", "..") for p in parts)


def below(path, root):
    return path.startswith(root + "/")


def hash_map(value, label, limit=MAX_ITEMS):
    require(isinstance(value, dict) and len(value) <= limit, label + " is not a bounded map")
    require(all(isinstance(k, str) and isinstance(v, str) and HEX.fullmatch(v)
                for k, v in value.items()), label + " contains an invalid digest")


def strip_suffix(path, suffix, label):
    require(canonical(path, True) and path.endswith("/" + suffix),
            "Noncanonical or inconsistent " + label)
    prefix = path[:-len(suffix)-1]
    require(canonical(prefix, True), "Invalid prefix for " + label)
    return prefix


def in_planned_family(relative, roots):
    path = PurePosixPath(relative)
    return any(path.parent == stem.parent and path.name.startswith(stem.name + ".")
               for stem in roots)


def load_received(directory):
    """Bind the read metadata to the existing report and original inventory.

    Authentication of that receiver execution remains an independent prerequisite.
    The hashes returned here identify these exact bytes; they do not sign them.
    """
    base = Path(directory)
    require(base.is_dir() and not base.is_symlink(), "Receiver directory is absent or linked")
    require(not any(p.is_symlink() for p in base.absolute().parents), "Linked input ancestor")
    total, bindings = 0, {}

    def read(name):
        nonlocal total
        require(canonical(name, False), "Unsafe received relative path")
        path = base.joinpath(*name.split("/"))
        require(not any(p.is_symlink() for p in [path, *path.parents]), "Linked input path")
        require(stat.S_ISREG(path.stat().st_mode), "Metadata is not a regular file")
        with path.open("rb") as stream:
            raw = stream.read(MAX_JSON + 1)
        total += len(raw)
        require(total <= MAX_INPUT_TOTAL, "Aggregate metadata byte bound exceeded")
        value = decode(raw)
        bindings[name] = {"sha256": sha(raw), "bytes": len(raw)}
        return value

    report = read("receiver-report.json")
    require(report.get("transport_status") == "verified-complete-archive"
            and report.get("mode") == "final"
            and report.get("receiver_sha256") == RECEIVER_SHA256,
            "Expected the reviewed receiver's final complete-archive report")
    exported = report.get("exported_files")
    require(isinstance(exported, dict) and len(exported) <= MAX_ITEMS,
            "Invalid receiver exported-file map")

    def bound(name):
        value = read(name)
        require(exported.get(name) == bindings[name], "Receiver byte binding differs: " + name)
        return value

    checkpoint = bound("checkpoint.json")
    pins = bound("expected-pins.json")
    inventory = checkpoint.get("files_sha256")
    hash_map(inventory, "Checkpoint inventory")
    require(all(canonical(p, False) for p in inventory), "Unsafe checkpoint inventory path")
    prefixes = {"/".join(p.split("/")[:2]) for p in inventory if p.startswith("runs/")}
    require(len(prefixes) == 1, "Expected exactly one original checkpoint run")
    prefix = prefixes.pop()
    require(re.fullmatch(r"runs/[0-9]+", prefix), "Invalid original run prefix")
    documents = {}
    for filename in ("plan.json", "strict-results.json", "strict-inherited.json", "summary.json"):
        name = prefix + "/" + filename
        documents[filename] = bound(name)
        require(inventory.get(name) == bindings[name]["sha256"],
                "Original checkpoint byte binding differs: " + name)

    producer = checkpoint.get("producer", {})
    require(checkpoint.get("identity") == pins.get("identity")
            and checkpoint.get("source_commit") == pins.get("integration_commit")
            and producer.get("GITHUB_SHA") == pins.get("integration_commit")
            and producer.get("GITHUB_RUN_ID") == str(pins.get("run_id"))
            and producer.get("GITHUB_RUN_ATTEMPT") == str(pins.get("run_attempt"))
            and producer.get("GITHUB_WORKFLOW_SHA") == pins.get("workflow_sha"),
            "Original checkpoint/pin provenance differs")
    for field in ("run_id", "run_attempt", "head_sha", "integration_commit",
                  "outer_zip_sha256", "outer_zip_bytes", "artifact_id"):
        require(report.get(field) == pins.get(field), "Receiver/pin identity differs: " + field)
    require(documents["summary.json"].get("plan") == documents["plan.json"]
            and documents["summary.json"].get("identity") == pins.get("identity")
            and documents["summary.json"].get("status") == "strict-roots-passed-review-required"
            and documents["summary.json"].get("exit_code") == 0,
            "Expected the original complete fresh-pass summary")
    return {"pins": pins, "checkpoint": checkpoint, "prefix": prefix,
            "plan": documents["plan.json"], "results": documents["strict-results.json"],
            "inherited": documents["strict-inherited.json"], "input_files": bindings}


def load_external_context(path):
    if path is None:
        return [], None
    with Path(path).open("rb") as stream:
        raw = stream.read(MIB + 1)
    require(len(raw) <= MIB, "External context byte bound exceeded")
    value = decode(raw)
    require(isinstance(value, dict) and isinstance(value.get("roots"), list)
            and len(value["roots"]) <= 64, "Invalid bounded external root context")
    roots = []
    for entry in value["roots"]:
        require(isinstance(entry, dict) and set(entry) == {
            "root", "kind", "qualification", "evidence_ref"}, "Unexpected external context fields")
        require(canonical(entry["root"], True)
                and entry["kind"] in ("toolchain", "package")
                and all(isinstance(entry[k], str) and 0 < len(entry[k]) <= 8192
                        for k in ("qualification", "evidence_ref")),
                "Invalid rooted external context")
        roots.append({**entry, "attribution": "caller-supplied; not independently validated by this audit"})
    return roots, {"sha256": sha(raw), "bytes": len(raw),
                   "meaning": "Attributed root context, not an acceptance ledger or decision"}


def audit(data, external_roots=()):
    pins, marker, plan = data["pins"], data["checkpoint"], data["plan"]
    results, inherited, prefix = data["results"], data["inherited"], data["prefix"]
    inventory = marker["files_sha256"]
    sources = pins["source_sha256"]
    hash_map(sources, "Pinned source map", ROOT_COUNT)
    require(len(sources) == ROOT_COUNT and all(MODULE.fullmatch(m) for m in sources),
            "Expected 110 exact pinned project roots")
    roots = set(sources)
    require(plan.get("source_commit") == pins["integration_commit"]
            and plan.get("source_sha256") == sources
            and isinstance(plan.get("roots"), list) and len(plan["roots"]) == ROOT_COUNT
            and set(plan["roots"]) == roots, "Original plan differs from pinned complete scope")
    records = results.get("records")
    require(isinstance(records, list) and len(records) == ROOT_COUNT
            and {r.get("module") for r in records} == roots,
            "Expected exactly 110 unique original records")
    require(results.get("audits") == plan.get("audits"), "Original audit list differs")
    require(inherited.get("inputs_stable") is True
            and isinstance(inherited.get("owned_roots"), list)
            and len(inherited["owned_roots"]) == ROOT_COUNT
            and set(inherited["owned_roots"]) == roots, "Original inherited scope/stability differs")
    borrowed = inherited.get("borrowed")
    require(isinstance(borrowed, dict) and len(borrowed) <= MAX_ITEMS, "Invalid inherited map")
    identity = pins["identity"]
    abi = sha(json.dumps(identity, sort_keys=True).encode())[:32]
    families = [PurePosixPath(*m.split(".")) for m in sorted(roots)]
    fresh, tuples, record_headers = {}, set(), []
    imports_total = 0

    for index, record in enumerate(records):
        module = record["module"]
        require(record.get("status") == "passed" and record.get("exit_code") == 0
                and record.get("inputs_stable") is True
                and record.get("source_sha256") == sources[module]
                and record.get("compiler_sha256") == identity["compiler_sha256"],
                "Expected a passed exact-source/compiler record: " + module)
        command, invoked = record.get("compiler_command"), record.get("command")
        require(isinstance(command, list) and len(command) == 9
                and all(isinstance(v, str) for v in command)
                and command[1:3] == ["-DwarningAsError=true", "-j1"]
                and re.fullmatch(r"-M[1-9][0-9]*", command[3])
                and command[4] == "-o" and command[6] == "-i",
                "Compiler command differs from pinned ci.py: " + module)
        require(isinstance(invoked, list) and len(invoked) == len(command)
                and invoked[1:] == command[1:] and canonical(invoked[0], True)
                and canonical(command[0], True) and command[0].endswith("/bin/lean"),
                "Gate/real compiler arguments or paths differ: " + module)
        stem = module.replace(".", "/")
        repo = strip_suffix(command[-1], stem + ".lean", "full source path")
        fresh_root = strip_suffix(command[5], stem + ".olean", "full -o path")
        require(strip_suffix(command[7], stem + ".ilean", "full -i path") == fresh_root,
                "The -o and -i roots disagree")
        require(fresh_root == repo + "/.lean-ci/" + prefix + "/strict"
                and invoked[0] == repo + "/.lean-ci/toolchains/" + abi + "/bin/lean",
                "Paths differ from the pinned default-state producer layout")
        tuples.add((repo, fresh_root, command[0], invoked[0]))
        outputs = record.get("outputs_sha256")
        hash_map(outputs, "Fresh outputs", len(FACETS))
        require(set(outputs) == {"strict/" + stem + f for f in FACETS},
                "Fresh record does not contain exactly its six expected facets")
        inputs = record.get("imports_sha256")
        hash_map(inputs, "Original imports")
        imports_total += len(inputs)
        require(imports_total <= MAX_IMPORTS, "Aggregate import-entry bound exceeded")
        record_headers.append({"module": module, "record_index": index,
                               "original_import_count": len(inputs)})
        for relative, digest in outputs.items():
            absolute = fresh_root + "/" + relative[len("strict/"):]
            require(absolute not in fresh, "Duplicate full fresh output path")
            archive_path = prefix + "/" + relative
            fresh[absolute] = {
                "module": module, "record_index": index, "output_key": relative,
                "sha256": digest, "checkpoint_path": archive_path,
                "checkpoint_sha256": inventory.get(archive_path),
                "inventory_match": inventory.get(archive_path) == digest}
    require(len(tuples) == 1, "Original receipts disagree on producer paths/compiler/gate")
    repo, fresh_root, compiler, gate = tuples.pop()

    contexts = [
        {"root": compiler[:-len("/bin/lean")] + "/lib/lean", "kind": "toolchain",
         "qualification": "Recorded real compiler path and pinned executable SHA only; individual library recipe not established here.",
         "evidence_ref": "original compiler_command[0], compiler_sha256 and checkpoint identity",
         "attribution": "Derived from pinned producer source and original receipt"},
        {"root": gate[:-len("/bin/lean")] + "/lib/lean", "kind": "toolchain",
         "qualification": "Pinned ci.py links the overlay library to the real toolchain; individual library recipe not established here.",
         "evidence_ref": "ci.py build overlay construction and original command[0]",
         "attribution": "Derived from pinned producer source and original receipt"},
        *external_roots,
    ]
    for context in contexts:
        root = context["root"]
        require(canonical(root, True) and root != fresh_root
                and not below(root, fresh_root) and not below(fresh_root, root),
                "External context may not overlap the fresh namespace")
        require(root != repo and not below(repo, root)
                and root != repo + "/.lake/build/lib/lean"
                and not below(root, repo + "/.lake/build/lib/lean"),
                "Project build outputs are not external-root context")
    contexts.sort(key=lambda x: (x["root"], x["kind"], x["evidence_ref"]))

    borrowed_rows, borrowed_index = [], {}
    for target, info in sorted(borrowed.items()):
        reasons = []
        row = {"target": target, "original_record": info}
        if not canonical(target, True) or not below(target, fresh_root):
            reasons.append("borrowed-target-outside-canonical-fresh-root")
        if not isinstance(info, dict) or set(info) != {"source", "sha256"}:
            reasons.append("invalid-borrowed-record-shape")
        relative = target[len(fresh_root)+1:] if below(target, fresh_root) else None
        if relative is not None:
            if not canonical(relative, False):
                reasons.append("noncanonical-borrowed-relative-path")
            if in_planned_family(relative, families):
                reasons.append("borrowed-planned-module-family")
            expected_source = repo + "/.lake/build/lib/lean/" + relative
            row["expected_original_source"] = expected_source
            if not isinstance(info, dict) or info.get("source") != expected_source:
                reasons.append("borrowed-original-source-path-mismatch")
        if not isinstance(info, dict) or not isinstance(info.get("sha256"), str) or not HEX.fullmatch(info["sha256"]):
            reasons.append("invalid-borrowed-sha256")
        if target in fresh:
            reasons.append("fresh-borrowed-overlap")
        if relative is not None and prefix + "/strict/" + relative in inventory:
            reasons.append("borrowed-strict-path-unexpectedly-packed")
        row.update(structural_join="unresolved" if reasons else "exact-target-source-hash-record",
                   reasons=reasons,
                   qualification="No universal source-to-CAS or prior acceptance ledger is serialized by ci.py; not a new acceptance gate.")
        borrowed_rows.append(row)
        borrowed_index[target] = (len(borrowed_rows)-1, row)

    entries, counts, reasons_count, per_record = [], Counter(), Counter(), []
    fresh_used, borrowed_used = set(), set()
    for record_index, record in enumerate(records):
        positions = []
        for path, digest in sorted(record["imports_sha256"].items()):
            row = {"consumer": record["module"], "consumer_record_index": record_index,
                   "path": path, "sha256": digest, "kind": "unresolved", "reasons": []}
            if not canonical(path, True):
                row["reasons"].append("noncanonical-original-import-path")
            elif path in fresh and path in borrowed_index:
                row["reasons"].append("fresh-borrowed-overlap")
            elif path in fresh:
                candidate = fresh[path]
                row["fresh_output"] = candidate
                if candidate["record_index"] >= record_index:
                    row["reasons"].append("fresh-output-not-from-earlier-passed-record")
                if digest != candidate["sha256"]:
                    row["reasons"].append("fresh-import-output-hash-mismatch")
                if not candidate["inventory_match"]:
                    row["reasons"].append("fresh-output-inventory-hash-mismatch")
                if not row["reasons"]:
                    row["kind"] = "fresh-planned"
                    fresh_used.add(path)
            elif path in borrowed_index:
                borrowed_index_number, candidate = borrowed_index[path]
                row["borrowed_record_index"] = borrowed_index_number
                row["reasons"].extend(candidate["reasons"])
                info = candidate["original_record"]
                if not isinstance(info, dict) or digest != info.get("sha256"):
                    row["reasons"].append("borrowed-import-hash-mismatch")
                if not row["reasons"]:
                    row["kind"] = "borrowed-project"
                    borrowed_used.add(path)
            elif below(path, fresh_root):
                row["reasons"].append("unregistered-fresh-path")
            elif below(path, repo + "/.lake/build/lib/lean"):
                row["reasons"].append("project-import-outside-fresh-namespace")
            else:
                matches = [i for i, context in enumerate(contexts) if below(path, context["root"])]
                if len(matches) == 1:
                    context_index = matches[0]
                    relative = path[len(contexts[context_index]["root"])+1:]
                    if relative.startswith(("JainFirst/", "JainFirst.")):
                        row["reasons"].append("project-import-outside-fresh-namespace")
                    else:
                        row["kind"] = "external"
                        row["external_context_index"] = context_index
                elif len(matches) > 1:
                    row["reasons"].append("ambiguous-external-root-context")
                else:
                    row["reasons"].append("unmatched-original-path")
            counts[row["kind"]] += 1
            reasons_count.update(row["reasons"])
            positions.append(len(entries))
            entries.append(row)
        per_record.append({**record_headers[record_index], "import_entry_indices": positions})

    structural_issues = (counts["unresolved"] > 0
                         or any(not v["inventory_match"] for v in fresh.values())
                         or any(r["reasons"] for r in borrowed_rows))
    return {
        "schema": SCHEMA,
        "structural_join_status": "unresolved" if structural_issues else "consistent",
        "purpose": "Exact original import-facet joins; no mathematical or cache-admission decision",
        "proof_acceptance": "not-assessed",
        "additional_acceptance_policy": "none",
        "producer_source_interpretation": PRODUCER_SOURCE,
        "identity": {k: pins[k] for k in ("run_id", "run_attempt", "head_sha", "integration_commit",
                                          "artifact_id", "outer_zip_sha256")},
        "input_files": data.get("input_files", {}),
        "producer_paths": {"repository": repo, "original_run_prefix": prefix,
                           "fresh_root": fresh_root, "real_compiler": compiler, "gate": gate,
                           "abi_key": abi,
                           "gate_check": "Exact argument preservation and source-defined path; runtime gate body is not separately serialized."},
        "counts": {"planned_roots": len(records), "fresh_facets": len(fresh),
                   "fresh_facets_matching_inventory": sum(v["inventory_match"] for v in fresh.values()),
                   "imports": len(entries), "classification": {k: counts[k] for k in
                                      ("fresh-planned", "borrowed-project", "external", "unresolved")},
                   "unresolved_reasons": dict(sorted(reasons_count.items())),
                   "distinct_fresh_paths_imported": len(fresh_used),
                   "distinct_borrowed_paths_imported": len(borrowed_used),
                   "borrowed_records": len(borrowed_rows),
                   "borrowed_records_with_structural_issues": sum(bool(r["reasons"]) for r in borrowed_rows)},
        "fresh_outputs": [{"path": path, **info} for path, info in sorted(fresh.items())],
        "borrowed_records": borrowed_rows,
        "external_context": contexts,
        "records": per_record,
        "imports": entries,
        "evidence_limits": [
            "The authenticated original receiver execution and source/control review are external prerequisites; this report does not authenticate its own inputs.",
            "Fresh joins use exact full producer paths, earlier passed records and original inventory hashes; no basename, suffix-only or same-digest reassignment occurs.",
            "ci.py deliberately removes borrowed links and excludes them from run strict payloads; absence of borrowed bodies is expected.",
            "The checkpoint does not serialize a universal project-build-path to Lake CAS/source qualification map.",
            "External root attribution and stable recorded hashes do not by themselves certify every library facet's source recipe.",
            "Missing individual source/CAS qualification is a diagnostic limit, not a new acceptance gate; existing Lake/config/compiler provenance and recursive audit requirements remain unchanged.",
            "Lean audit text and integer fingerprints are not parsed or transformed by this tool.",
        ],
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--received", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--external-roots", type=Path,
                        help="Optional exact rooted attribution context; not an acceptance ledger")
    args = parser.parse_args(argv)
    try:
        data = load_received(args.received)
        contexts, context_binding = load_external_context(args.external_roots)
        report = audit(data, contexts)
        report["external_context_file"] = context_binding
        encoded = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
        require(len(encoded) <= MAX_REPORT, "Report byte bound exceeded")
        with args.output.open("xb") as stream:
            stream.write(encoded)
        print(json.dumps({"report_sha256": sha(encoded), "report_bytes": len(encoded),
                          "counts": report["counts"], "proof_acceptance": "not-assessed"}, sort_keys=True))
        return 0
    except (InvalidInput, OSError, KeyError, TypeError, ValueError, RecursionError) as error:
        print("Import join audit could not produce a report: " + str(error), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
