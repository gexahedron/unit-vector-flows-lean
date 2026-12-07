#!/usr/bin/env python3
"""Independent raw-byte check for the pinned proper-stage index-two proof.

This checker does not import the producer driver, invoke Lean, mutate any proof
source, or accept a precomputed PASS label. It hashes raw receipt inputs and all
six fresh output parts, and independently accounts for the complete audit log.
A successful hosted check remains subject to external run/artifact review.
"""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

PIN = "45624d2f427af6338677828c61915f1032aa610b"
PREFIX = "JainFirst.Unconditional.NativeStageIndexTwoBreaking."
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
CONFIG = {
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
}
SOURCE = {
    "Audit": "1d3e5f9ab5772bbd02d1fccd383d7caacd13adaec07993322756ed0c468a386d",
    "Consumer": "84a37aeadbc7477888483fcab39a8f791ac409f55c5c0be9af20609c06bc8dcf",
    "Index": "3947d871785c9709e3d16ccfbe42a82d90458413fcb422693c6e6152a7d9aae9",
    "Main": "b0f4de629a1182bf3f0150e1a109c8b62e6ce6e985488834e3c72cc4dd8978f3",
    "Profiles": "40f658ebeb9f4a27c6980196b0843cd9b834cf312bb52c6d2152f2b41bb5ee55",
}
DEPENDENCY_SOURCES = {
    "JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles": "59034a03e8624bdc574630a4aba5741eed1d9e3474cc2dcfbe058e50fcf78f08",
    "JainFirst.Pairwise.NativeSelectedStageLowDimConservationNoBubble": "9b0fca9735c32f24731f99285583229b3ece0b3034bdffb4521bbd5a7e48187e",
    "JainFirst.Floer.NativeStripC0SmoothStageProfiles": "b1c99a28322d6ced0bea5f0ea7c1827c2ca6e2648588fa53594f4f470cb40fca",
}
OWNED = {PREFIX + short for short in SOURCE}
FRESH = OWNED | set(DEPENDENCY_SOURCES)
ORIGINS = {PREFIX + short for short in ("Index", "Profiles", "Main", "Consumer")}
REQUIRED = {
    PREFIX + "fixedIndex_source_energy_eq": PREFIX + "Index",
    PREFIX + "profile_index_two_data": PREFIX + "Index",
    PREFIX + "RetainedProfileBreaking": PREFIX + "Profiles",
    PREFIX + "RetainedProfileBreaking.converges": PREFIX + "Profiles",
    PREFIX + "exists_retainedProfileBreaking": PREFIX + "Profiles",
    PREFIX + "RetainedProfileBreaking.level_index_eq": PREFIX + "Main",
    PREFIX + "exists_indexTwo_retained_breaking": PREFIX + "Main",
    PREFIX + "Consumer.original_action_on_arbitrary_retained_profiles": PREFIX + "Consumer",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
HASH_CACHE = {}

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)

def read_json(path):
    with Path(path).open(encoding="utf-8") as stream:
        return json.load(stream)

def regular(path):
    path = Path(path)
    need(path.is_file() and not path.is_symlink(), "Missing owned regular file: " + str(path))
    return path

def digest(path):
    path = Path(path)
    before = path.stat()
    key = (str(path.resolve()), before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
    if key in HASH_CACHE:
        return HASH_CACHE[key]
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    after = path.stat()
    need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns),
         "File changed during independent hashing: " + str(path))
    value = h.hexdigest()
    HASH_CACHE[key] = value
    return value

class JsonStream:
    """Incremental standard-library JSON reader; one object entry in memory."""
    def __init__(self, path):
        self.stream = Path(path).open(encoding="utf-8")
        self.buffer = ""
        self.pos = 0
        self.eof = False
        self.decoder = json.JSONDecoder()

    def close(self):
        self.stream.close()

    def more(self):
        self.buffer = self.buffer[self.pos:]
        self.pos = 0
        chunk = self.stream.read(65536)
        if chunk:
            self.buffer += chunk
        else:
            self.eof = True

    def whitespace(self):
        while True:
            while self.pos < len(self.buffer) and self.buffer[self.pos].isspace():
                self.pos += 1
            if self.pos < len(self.buffer) or self.eof:
                return
            self.more()

    def peek(self):
        self.whitespace()
        need(self.pos < len(self.buffer), "Unexpected end of JSON")
        return self.buffer[self.pos]

    def take(self, char):
        need(self.peek() == char, "Unexpected JSON delimiter, expected " + char)
        self.pos += 1

    def value(self):
        self.whitespace()
        while True:
            try:
                value, end = self.decoder.raw_decode(self.buffer, self.pos)
                if end == len(self.buffer) and not self.eof:
                    self.more()
                    continue
                self.pos = end
                return value
            except json.JSONDecodeError:
                need(not self.eof, "Malformed or truncated JSON value")
                self.more()

def object_entries(path, key):
    """Stream values of one top-level object field; no full inventory reload."""
    stream = JsonStream(path)
    try:
        stream.take("{")
        first = True
        while stream.peek() != "}":
            if not first:
                stream.take(",")
            first = False
            name = stream.value()
            need(isinstance(name, str), "JSON object key is not a string")
            stream.take(":")
            if name != key:
                stream.value()
                continue
            stream.take("{")
            inner_first = True
            while stream.peek() != "}":
                if not inner_first:
                    stream.take(",")
                inner_first = False
                child = stream.value()
                need(isinstance(child, str), "JSON object key is not a string")
                stream.take(":")
                yield child, stream.value()
            stream.take("}")
            return
        raise RuntimeError("Missing JSON object field: " + key)
    finally:
        stream.close()

def select_nodes(path, wanted):
    found = {}
    seen = set()
    for module, row in object_entries(path, "nodes"):
        need(module not in seen, "Duplicate closure module: " + module)
        seen.add(module)
        if module in wanted:
            found[module] = row
    need(set(found) == wanted, "Missing needed actual closure nodes: " + str(sorted(wanted - set(found))))
    return found

def output_stem(work, module, node):
    if module.startswith("JainFirst.") or module in OWNED:
        root = work / "build/lib/lean"
    else:
        root = Path(node["root"]) / ".lake/build/lib/lean"
    return root / module.replace(".", "/")

def checked_audit(path):
    declarations, owner_rows, summary_rows = {}, {}, []
    allowed_union = set()
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            for tag in ("AXIOMS", "ORIGIN", "SUMMARY"):
                marker = "NATIVE_STAGE_INDEX_TWO_" + tag + " "
                if marker not in line:
                    continue
                row = json.loads(line.split(marker, 1)[1])
                if tag == "AXIOMS":
                    name, owner = row["name"], row["module"]
                    need(name not in declarations, "Duplicate audit declaration: " + name)
                    need(owner in ORIGINS, "Unexpected declaration origin: " + owner)
                    need(isinstance(row["private"], bool) and isinstance(row["required_public"], bool),
                         "Audit flags are not Boolean: " + name)
                    need(set(row["axioms"]) <= ALLOWED, "Forbidden recursive axiom in " + name)
                    need(row["required_public"] == (name in REQUIRED), "Required-head flag mismatch: " + name)
                    if name in REQUIRED:
                        need(REQUIRED[name] == owner and not row["private"], "Wrong required public origin: " + name)
                    declarations[name] = row
                    allowed_union.update(row["axioms"])
                elif tag == "ORIGIN":
                    owner = row["module"]
                    need(owner not in owner_rows, "Duplicate audit origin summary: " + owner)
                    owner_rows[owner] = row
                else:
                    summary_rows.append(row)
    need(set(owner_rows) == ORIGINS and len(summary_rows) == 1, "Audit origin/summary cardinality mismatch")
    need(set(REQUIRED) <= set(declarations), "Missing explicit required public head")
    summary = summary_rows[0]
    need(summary["origins"] == 4 and summary["required_public"] == 8,
         "Audit must have exactly four origins and eight required heads")
    need(summary["declarations"] == len(declarations) and
         summary["private"] == sum(row["private"] for row in declarations.values()) and
         summary["required_public"] == sum(row["required_public"] for row in declarations.values()),
         "Audit aggregate counts differ from raw declarations")
    need(set(summary["distinct_axioms"]) == allowed_union <= ALLOWED, "Audit distinct-axiom set differs")
    for owner in sorted(ORIGINS):
        rows = [row for row in declarations.values() if row["module"] == owner]
        observed = owner_rows[owner]
        need(rows and observed["declarations"] == len(rows) and
             observed["private"] == sum(row["private"] for row in rows) and
             observed["required_public"] == sum(row["required_public"] for row in rows),
             "Audit per-origin accounting differs: " + owner)
    names = {owner: sorted(name for name, row in declarations.items() if row["module"] == owner)
             for owner in sorted(ORIGINS)}
    return {"summary": summary, "origins": owner_rows, "actual_origin_names": names,
            "actual_origin_names_sha256": hashlib.sha256(canonical(names).encode()).hexdigest(),
            "log_sha256": digest(path), "required_public_heads": REQUIRED}

def validate(args):
    repo, work, plan_path = Path(args.proof_root).absolute(), Path(args.work_root).absolute(), Path(args.plan).absolute()
    plan = read_json(plan_path)
    need(plan["proof_commit"] == PIN and plan["repository"] == "gexahedron/unit-vector-flows-lean",
         "Unreviewed proof pin or repository")
    need(set(plan["roots"]) | {plan["consumer"]["module"]} == OWNED, "Fresh owned target set differs")
    need(set(plan["fresh_dependencies"]) == set(DEPENDENCY_SOURCES), "Scoped fresh prerequisite set differs")
    need(plan["strict_policy"]["compiler_arguments"] == ["-j1", "-M8192", "-DwarningAsError=true"] and
         plan["strict_policy"]["required_output_suffixes"] == list(PARTS),
         "Strict compiler recipe or six-part output contract differs")
    head = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    need(head == PIN, "Proof checkout HEAD differs from reviewed pin")
    source_rows = {}
    for short, expected in SOURCE.items():
        relative = "JainFirst/Unconditional/NativeStageIndexTwoBreaking/" + short + ".lean"
        path = regular(repo / relative)
        need(digest(path) == expected and plan["source_sha256"][relative] == expected,
             "Reviewed proof source changed: " + relative)
        source_rows[relative] = {"sha256": expected, "bytes": path.stat().st_size}
    for module, expected in DEPENDENCY_SOURCES.items():
        relative = module.replace(".", "/") + ".lean"
        path = regular(repo / relative)
        need(digest(path) == expected and plan["source_sha256"][relative] == expected,
             "Pinned prerequisite source changed: " + relative)
        source_rows[relative] = {"sha256": expected, "bytes": path.stat().st_size}
    for name, expected in CONFIG.items():
        need(digest(regular(repo / name)) == expected and plan["configuration_sha256"][name] == expected,
             "Original project configuration differs: " + name)
    identity_path = regular(work / "evidence/identity.json")
    identity = read_json(identity_path)
    need(identity["proof_commit"] == PIN and identity["plan_sha256"] == digest(plan_path), "Run/plan identity differs")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_REPOSITORY"):
        need(identity["ci"][key] == os.environ.get(key), "Independent check belongs to another CI identity: " + key)
    prepared = read_json(regular(work / "evidence/prepared.json"))
    need(prepared["complete"] is True, "Preparation incomplete")
    for key, name in (("identity_sha256", "identity.json"), ("closure_sha256", "closure.json"),
                      ("external_inputs_sha256", "external-inputs.json"), ("restoration_sha256", "restoration.json")):
        need(prepared[key] == digest(regular(work / "evidence" / name)), "Prepared evidence changed: " + name)
    receipts_dir = work / "build/receipts"
    fresh_paths = sorted(receipts_dir.glob("*.json"))
    fresh_names = {path.name[:-5] for path in fresh_paths}
    need(fresh_names == FRESH and len(fresh_names) == 8,
         "Fresh receipts must cover exactly five owned roots and three scoped prerequisites")
    closure_path = regular(work / "evidence/closure.json")
    nodes = select_nodes(closure_path, fresh_names)
    direct = {dep for node in nodes.values() for dep in node["imports"]
              if dep.split(".")[0] not in ("Init", "Lean", "Std")}
    nodes.update(select_nodes(closure_path, direct - set(nodes)))
    compiler_path = work / "toolchain/lean-4.36.0-linux/bin/lean"
    need(digest(regular(compiler_path)) == COMPILER and plan["compiler"]["lean_binary_sha256"] == COMPILER,
         "Pinned compiler bytes differ")
    packages = read_json(repo / "lake-manifest.json")["packages"]
    lean_path = os.pathsep.join([str(work / "build/lib/lean")] +
                               [str(repo / ".lake/packages" / name / ".lake/build/lib/lean")
                                for name in sorted(p["name"] for p in packages)])
    checked = {}
    for receipt_path in fresh_paths:
        regular(receipt_path)
        q = read_json(receipt_path)
        module = receipt_path.name[:-5]
        node = nodes[module]
        stem = output_stem(work, module, node)
        need(q["schema"] == "stage-index-two-ci-fresh/v1" and q["module"] == module,
             "Unexpected fresh receipt schema or module: " + module)
        need(q["exit_code"] == 0 and q["lean_exit_code"] == 0 and q["stable"] is True and
             q["all_six_artifacts"] is True and q["warningAsError"] is True,
             "Failed, unstable or incomplete fresh compiler record: " + module)
        need(q["run_identity"] == identity and q["compiler_sha256"] == COMPILER and
             q["cwd"] == str(repo) and q["LEAN_PATH"] == lean_path and q["LEAN_NUM_THREADS"] == "1",
             "Compiler/environment/source identity differs: " + module)
        need(q["command"] == [str(compiler_path), "-j1", "-M8192", "-DwarningAsError=true",
                             "-o", str(stem) + ".olean", "-i", str(stem) + ".ilean", node["source"]],
             "Actual fresh compiler argv differs: " + module)
        need(q["import_records"] == node["import_records"] and
             [row[0] for row in node["import_records"]] == node["imports"],
             "Actual direct-import records differ: " + module)
        need(digest(node["source"]) == node["source_sha256"], "Actual source differs from parsed source: " + module)
        expected_inputs = {str(repo / name) for name in CONFIG} | {node["source"]}
        for dep in node["imports"]:
            if dep in nodes:
                expected_inputs.add(nodes[dep]["source"])
                expected_inputs.update(str(output_stem(work, dep, nodes[dep])) + suffix for suffix in PARTS)
            else:
                need(dep.split(".")[0] in ("Init", "Lean", "Std"), "Unaccounted non-core import: " + dep)
        before, after = q["source_and_imports_before"], q["source_and_imports_after"]
        need(before == after and set(after) == expected_inputs, "Raw exact input key set changed: " + module)
        for path, expected in after.items():
            need(digest(path) == expected, "Actual source/config/import bytes differ: " + path)
        expected_outputs = {str(stem) + suffix for suffix in PARTS}
        need(set(q["outputs"]) == expected_outputs, "Fresh output inventory is not exactly six parts: " + module)
        outputs = {}
        for path, expected in q["outputs"].items():
            part = regular(path)
            need(digest(part) == expected, "Fresh output bytes differ: " + path)
            outputs[path] = {"sha256": expected, "bytes": part.stat().st_size}
        log = regular(work / "build/logs" / (module + ".log"))
        need(digest(log) == q["log_sha256"], "Fresh raw log bytes differ: " + module)
        if module in OWNED:
            expected_imports = re.findall(r"(?m)^\s*(?:public\s+)?import(?:\s+all)?\s+([A-Za-z0-9_.]+)\s*$",
                                          Path(node["source"]).read_text())
            expected_project = [m for m in expected_imports if m.startswith("JainFirst.")]
            need([m for m in node["imports"] if m.startswith("JainFirst.")] == expected_project,
                 "Owned immutable header and actual import list differ: " + module)
        checked[module] = {"receipt_sha256": digest(receipt_path), "log_sha256": digest(log),
                           "source_sha256": node["source_sha256"], "raw_inputs": len(after),
                           "raw_inputs_sha256": hashlib.sha256(canonical(after).encode()).hexdigest(),
                           "outputs": outputs, "seconds": q["seconds"]}
    audit = checked_audit(work / "build/logs" / (PREFIX + "Audit.log"))
    inherited = read_json(work / "evidence/restoration.json")
    need(not (OWNED & set(inherited["modules"])), "Owned proof module was inherited")
    final_recheck = read_json(regular(work / "evidence/final-recheck.json"))
    need(final_recheck["all_checks_passed"] is True and set(final_recheck["required_fresh"]) == OWNED and
         set(final_recheck["fresh_modules"]) == fresh_names, "Producer recheck does not describe the actual raw fresh set")
    return {
        "schema": "stage-index-two-independent-raw-review/v1",
        "status": "RAW_BYTE_AND_TRANSCRIPT_CHECKS_PASS_EXTERNAL_RUN_ARTIFACT_REVIEW_PENDING",
        "proof_commit": PIN, "independent_checker_sha256": digest(Path(__file__)),
        "plan_sha256": digest(plan_path), "identity_sha256": digest(identity_path),
        "run_identity": identity, "sources": source_rows, "configuration_sha256": CONFIG,
        "compiler_sha256": COMPILER, "required_owned": sorted(OWNED), "fresh_modules_checked": len(checked),
        "owned_output_parts_checked": len(OWNED) * len(PARTS),
        "fresh_output_parts_checked": len(checked) * len(PARTS), "fresh_records": checked,
        "audit": audit, "raw_inputs_hash_cache_entries": len(HASH_CACHE),
        "finished_unix": time.time(),
        "scope": "Independent implementation checks raw inputs, strict compiler receipts, all fresh output bytes and exhaustive owned audit rows. The inherited checkpoint chain remains separately documented in the producer's authenticated raw evidence. External verification of this exact CI run and exported artifact bytes remains required.",
    }

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--proof-root", required=True)
    parser.add_argument("--work-root", required=True)
    parser.add_argument("--plan", required=True)
    args = parser.parse_args()
    destination = Path(args.work_root) / "evidence/independent-verification.json"
    try:
        result = validate(args)
    except Exception as error:
        result = {"schema": "stage-index-two-independent-raw-review/v1",
                  "status": "FAIL", "proof_commit": PIN, "error": repr(error), "finished_unix": time.time()}
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        print("INDEPENDENT_STAGE_INDEX_TWO_REVIEW_FAIL " + repr(error), flush=True)
        raise
    destination.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("INDEPENDENT_STAGE_INDEX_TWO_REVIEW_PASS " + canonical({
        "proof_commit": result["proof_commit"], "fresh_modules_checked": result["fresh_modules_checked"],
        "owned_output_parts_checked": result["owned_output_parts_checked"],
        "fresh_output_parts_checked": result["fresh_output_parts_checked"],
        "audit_summary": result["audit"]["summary"],
        "report_sha256": digest(destination),
        "scope": "Raw-byte checks passed; external run/artifact review remains required."}), flush=True)

if __name__ == "__main__":
    main()
