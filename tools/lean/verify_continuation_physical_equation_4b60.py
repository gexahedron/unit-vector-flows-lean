#!/usr/bin/env python3
"""Independent original-byte receiver for continuation physical equations.

The ZIP/tar, original dependency receipt and actual compiler-input primitives
come from pinned, unchanged repository receivers. This lane supplies its own
exact scope and receipt schema. Nothing is reconstructed or normalized to pass
another lane's checker. Complete type/body DAGs are independently decoded, while
their identity is anchored to the reviewed strict Lean roundtrip and exact
source/log binding. This is evidence verification, not a second compilation.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import tempfile


def load_pinned(filename, expected_blob):
    path = Path(__file__).with_name(filename)
    raw = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if blob != expected_blob:
        raise ValueError("Unreviewed common receiver: " + filename)
    spec = importlib.util.spec_from_file_location(filename.removesuffix(".py"), path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


base = load_pinned("verify_continuation_nearby_5f89.py", "333573a074a3929a0d473b0c01311efc5b330d8c")
dag = load_pinned("disc_physical_equation_verify_1da18.py", "5c7d4ce4b7e66f2b1afe402047ad7a5d03bb539c")
require, sha, file_hash = base.require, base.sha, base.file_hash
decode, read_json = base.decode, base.read_json
indexed, integer, hashes = base.indexed, base.integer, base.hashes
module_path, source_name = base.module_path, base.source_name
GitSources, lean_imports = base.GitSources, base.lean_imports
artifact_outputs, fresh_record = base.artifact_outputs, base.fresh_record
preserved_evidence, original_to_host = base.preserved_evidence, base.original_to_host

REPOSITORY = base.REPOSITORY
BRANCH = "codex/continuation-physical-equation-20261209-4b60"
WORKFLOW = ".github/workflows/continuation-physical-equation-check-4b60.yml"
SPEC = "ci/lean/contributions/continuation-physical-equation-20261209-4b60.json"
HELPER = "tools/lean/continuation_physical_equation_check_4b60.py"
PREFIX = "JainFirst.Unconditional.ContinuationPhysicalEquation."
OWNERS = {PREFIX + part for part in ("Generic", "Family", "Retained", "Paper")}
AUDIT = PREFIX + "Audit"
ROOTS = OWNERS | {AUDIT}
ACTION = "continuation-maps--breaking-physical-equation"
STATE = base.HOST_ROOT + "/.lean-ci-physical-equation-4b60"
RUN_PATH = re.compile(re.escape(STATE) + r"/runs/[0-9]{10,30}")
TYPE_SCHEMA = "continuation-physical-equation-expr-dag-4b60/v1"
HEADS = {
    PREFIX + "physicalEquation_of_core": (PREFIX + "Generic", "theorem"),
    PREFIX + "physicalEquation_of_smooth": (PREFIX + "Generic", "theorem"),
    PREFIX + "FamilyPhysicalEquation": (PREFIX + "Family", "definition"),
    PREFIX + "familyPhysicalEquation": (PREFIX + "Family", "theorem"),
    PREFIX + "original_correction_maps_equation": (PREFIX + "Family", "theorem"),
    PREFIX + "CompactPhysicalEquation": (PREFIX + "Retained", "inductive"),
    PREFIX + "CompactPhysicalEquation.negative": (PREFIX + "Retained", "theorem"),
    PREFIX + "CompactPhysicalEquation.positive": (PREFIX + "Retained", "theorem"),
    PREFIX + "compactPhysicalEquation": (PREFIX + "Retained", "theorem"),
    PREFIX + "MovingPhysicalEquation": (PREFIX + "Retained", "inductive"),
    PREFIX + "MovingPhysicalEquation.negative": (PREFIX + "Retained", "theorem"),
    PREFIX + "MovingPhysicalEquation.positive": (PREFIX + "Retained", "theorem"),
    PREFIX + "movingPhysicalEquation": (PREFIX + "Retained", "theorem"),
    PREFIX + "PaperPhysicalEquation": (PREFIX + "Paper", "definition"),
    PREFIX + "paperPhysicalEquation": (PREFIX + "Paper", "theorem"),
    PREFIX + "retainedPaperFrames_physicalEquation": (PREFIX + "Paper", "theorem"),
}
BODIES = {PREFIX + "FamilyPhysicalEquation", PREFIX + "PaperPhysicalEquation"}
# Configure the unchanged generic functions for this explicitly fixed lane.
# No source text is executed after rewriting, and original receipts are never edited.
for key in ("BRANCH", "WORKFLOW", "SPEC", "HELPER", "PREFIX", "OWNERS",
            "AUDIT", "ROOTS", "ACTION", "STATE", "RUN_PATH"):
    setattr(base, key, globals()[key])
dag.DAG_SCHEMA = TYPE_SCHEMA
CONFIGS, SUFFIXES, STD3 = base.CONFIGS, base.SUFFIXES, base.STD3
HOST_ROOT, REAL_COMPILER = base.HOST_ROOT, base.REAL_COMPILER
OLD_ROOT = base.OLD_ROOT
COMPILER_HASH, HASH, COMMIT = base.COMPILER_HASH, base.HASH, base.COMMIT
MAX_MODULES = base.MAX_MODULES


def verify_provider(archive, provider, run, artifact_id, run_id, attempt, head):
    require(COMMIT.fullmatch(head), "Expected source must be a full Git commit")
    for value, label in ((artifact_id, "artifact"), (run_id, "run"), (attempt, "attempt")):
        integer(value, label, 1)
    require(provider["id"] == artifact_id and provider["expired"] is False
            and provider["name"] == f"continuation-physical-equation-check-4b60-{run_id}-{attempt}",
            "Artifact identity/name/expiry differs")
    execution = provider["workflow_run"]
    require(execution["id"] == run_id and execution["head_sha"] == head
            and execution["head_branch"] == BRANCH, "Artifact producer binding differs")
    require(run["id"] == run_id and run["run_attempt"] == attempt
            and run["head_sha"] == head and run["head_branch"] == BRANCH
            and run["repository"]["full_name"] == REPOSITORY
            and run["path"] == WORKFLOW and run["event"] == "push"
            and run["status"] == "completed" and run["conclusion"] == "success",
            "Expected successful independent producer differs")
    if "head_repository" in run:
        require(run["head_repository"]["full_name"] == REPOSITORY, "Unexpected head repository")
    size = integer(provider["size_in_bytes"], "provider byte count", 1)
    require(size < base.MAX_ZIP and archive.is_file() and not archive.is_symlink()
            and archive.stat().st_size == size, "Original ZIP size/type differs")
    digest = file_hash(archive)
    require(provider["digest"] == "sha256:" + digest, "Original provider ZIP digest differs")
    return digest


def audit_scope(source):
    text = source.decode("utf-8")
    owners_text = text.split("let owners : Array Name := #[", 1)[1].split("]", 1)[0]
    owners = re.findall(r"\x60([A-Za-z0-9_.]+)", owners_text)
    require(len(owners) == 4 and set(owners) == OWNERS, "Audit's four origins differ")
    required_text = text.split("let required : Array (Name × Name × String) := #[", 1)[1]
    required_text = required_text.split("  unless owners.size", 1)[0]
    rows = re.findall(r'\(\x60([A-Za-z0-9_.]+),\s*\x60([A-Za-z0-9_.]+),\s*"(theorem|definition|inductive)"\)', required_text)
    actual = {name: (owner, kind) for name, owner, kind in rows}
    require(len(rows) == len(actual) == 16 and actual == HEADS, "Audit's exact public head inventory differs")
    require(set(lean_imports(source)) & ROOTS == OWNERS, "Audit direct import scope differs")
    return {owner: {name for name, row in HEADS.items() if row[0] == owner} for owner in OWNERS}


def exact_universes(encoded):
    payload = decode(encoded.encode("utf-8"))
    names = []
    for row in payload["names"]:
        if row[0] == "anonymous":
            names.append(("anonymous",))
        else:
            names.append((row[0], names[row[1]], row[2]))
    return [names[index] for index in payload["universe_parameters"]]


def axiom_set(value, label):
    require(isinstance(value, list) and all(isinstance(a, str) for a in value)
            and len(value) == len(set(value)) and set(value) <= STD3, "Invalid axiom set: " + label)
    return set(value)


def verify_audit(data, source):
    scopes = audit_scope(source)
    parsed = {kind: [] for kind in ("PUBLIC", "BODY", "AXIOMS", "ORIGIN", "TOTAL")}
    marker = "CONTINUATION_PHYSICAL_EQUATION_"
    for line in data.decode("utf-8").splitlines():
        if marker not in line:
            continue
        require(line.count(marker) == 1, "Repeated audit marker")
        kind, separator, raw = line.split(marker, 1)[1].partition(" ")
        require(separator and kind in parsed, "Unknown/malformed audit marker")
        parsed[kind].append(decode(raw.encode("utf-8")))
    public = indexed(parsed["PUBLIC"], "name", "complete public type")
    bodies = indexed(parsed["BODY"], "name", "complete predicate body")
    declarations = indexed(parsed["AXIOMS"], "name", "actual-origin declaration")
    origins = indexed(parsed["ORIGIN"], "module", "actual origin")
    require(set(public) == set(HEADS) and set(bodies) == BODIES, "Missing/extra complete type/body")
    require(set(origins) == OWNERS and len(parsed["TOTAL"]) == 1, "Missing/extra origin/total")
    require(0 < len(declarations) < 100000, "Empty/unbounded declaration inventory")
    type_reports, body_reports, observed = {}, {}, set()
    for name, row in public.items():
        require(set(row) == {"name", "module", "kind", "level_parameters", "type_fingerprint",
                            "type_encoding", "type_roundtrip", "type"}, "Public type row schema")
        require((row["module"], row["kind"]) == HEADS[name]
                and row["type_encoding"] == TYPE_SCHEMA and row["type_roundtrip"] is True,
                "Public type owner/kind/codec/strict roundtrip differs")
        integer(row["type_fingerprint"], "public type fingerprint")
        report = dag.verify_type_dag(row["type"], row["level_parameters"])
        type_reports[name] = {**report, "module": row["module"], "kind": row["kind"],
                              "exact_encoding_sha256": sha(row["type"].encode("utf-8"))}
    for name, row in bodies.items():
        require(set(row) == {"name", "module", "body_encoding", "body_roundtrip", "body"}
                and row["module"] == HEADS[name][0] and row["body_encoding"] == TYPE_SCHEMA
                and row["body_roundtrip"] is True, "Predicate body schema/origin/strict roundtrip differs")
        report = dag.verify_type_dag(row["body"])
        require(exact_universes(row["body"]) == exact_universes(public[name]["type"]),
                "Predicate body universe Names differ from its declaration")
        body_reports[name] = {**report, "module": row["module"],
                              "exact_encoding_sha256": sha(row["body"].encode("utf-8"))}
    for name, row in declarations.items():
        require(set(row) == {"name", "module", "kind", "private", "exported", "required_public",
                            "type_fingerprint", "axioms"}, "Actual-origin row schema")
        require(row["module"] in OWNERS and type(row["private"]) is bool
                and type(row["exported"]) is bool and type(row["required_public"]) is bool,
                "Actual-origin declaration/visibility flags differ")
        require(row["private"] == name.startswith("_private."), "Private flag differs")
        require(row["kind"] in {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"},
                "Owned axiom or unknown declaration kind")
        integer(row["type_fingerprint"], "actual type fingerprint")
        observed.update(axiom_set(row["axioms"], name))
        require(row["required_public"] == (name in HEADS), "Required-public flag differs")
        if name in HEADS:
            require((row["module"], row["kind"]) == HEADS[name] and row["exported"] and not row["private"]
                    and row["type_fingerprint"] == public[name]["type_fingerprint"],
                    "Complete type is not bound to the required exported actual-origin declaration")
    require(set(HEADS) <= set(declarations), "Missing required actual-origin head")
    fields = {"declarations", "private", "exported", "required_public",
              "required_theorems", "required_definitions", "required_inductives"}
    def check_counts(row, entries, names):
        for field in fields:
            integer(row[field], "audit count " + field)
        expected = {"declarations": len(entries),
                    "private": sum(r["private"] for r in entries),
                    "exported": sum(r["exported"] for r in entries),
                    "required_public": len(names),
                    "required_theorems": sum(HEADS[n][1] == "theorem" for n in names),
                    "required_definitions": sum(HEADS[n][1] == "definition" for n in names),
                    "required_inductives": sum(HEADS[n][1] == "inductive" for n in names)}
        require({field: row[field] for field in fields} == expected, "Audit origin/total counts differ")
    for owner, row in origins.items():
        require(set(row) == fields | {"module", "distinct_axioms"}, "Origin count schema")
        entries = [r for r in declarations.values() if r["module"] == owner]
        require(entries, "Empty actual origin")
        check_counts(row, entries, scopes[owner])
        union = set().union(*(set(r["axioms"]) for r in entries))
        require(axiom_set(row["distinct_axioms"], owner) == union, "Origin axiom union differs")
    total = parsed["TOTAL"][0]
    require(set(total) == fields | {"modules", "allowed_axioms", "distinct_axioms"}
            and total["modules"] == 4 and set(total["allowed_axioms"]) == STD3
            and len(total["allowed_axioms"]) == 3, "Total schema/origin/allowed axioms differs")
    check_counts(total, list(declarations.values()), set(HEADS))
    require(axiom_set(total["distinct_axioms"], "total") == observed, "Total axiom union differs")
    return {"origins": 4, "public_types": 16, "predicate_bodies": 2,
            "actual_declarations": len(declarations), "private_declarations": total["private"],
            "recursive_axioms": sorted(observed), "complete_types": type_reports,
            "complete_predicate_bodies": body_reports}


def verify_sources(manifest, directory, git, head):
    inventory = manifest["files"]
    required = {source_name(module) for module in ROOTS} | {
        "source/" + name for name in (*CONFIGS, SPEC, WORKFLOW, HELPER,
                                      "tools/lean/ci.py", "tools/lean/lean_gate.py")}
    actual = {name for name in inventory if name.startswith("source/")}
    require(actual == required, "Packaged source/configuration/gate scope differs")
    for name in actual:
        require(inventory[name]["sha256"] == git.digest(name[7:])
                and (directory / name).read_bytes() == git.read(name[7:]),
                "Packaged source differs from exact Git commit: " + name)
    configuration = {name: git.digest(name) for name in CONFIGS}
    identity = base.expected_identity(configuration)
    require(manifest["identity"] == identity, "Pinned compiler/platform/configuration identity differs")
    spec = read_json(directory / ("source/" + SPEC))
    require(set(spec) == {"action", "roots", "audits"} and spec["action"] == ACTION
            and isinstance(spec["roots"], list) and len(spec["roots"]) == 4
            and set(spec["roots"]) == OWNERS and spec["audits"] == [AUDIT],
            "Contribution does not specify the exact four implementation roots and audit")
    closure = read_json(directory / "provenance/source-closure.json")
    require(closure["source_commit"] == head and closure["roots"] == sorted(ROOTS), "Source closure producer/scope")
    source_hashes = hashes(closure["source_sha256"], "source closure")
    edges = closure["imports"]
    require(isinstance(edges, dict) and set(edges) == set(source_hashes)
            and ROOTS <= set(edges) and len(edges) <= MAX_MODULES, "Source closure inventory differs")
    for module, dependencies in edges.items():
        path = module_path(module) + ".lean"
        require(isinstance(dependencies, list) and all(isinstance(d, str) for d in dependencies)
                and source_hashes[module] == git.digest(path)
                and dependencies == lean_imports(git.read(path)), "Actual source/import header differs: " + module)
    visited, active = set(), set()
    def visit(module):
        require(module in edges and module not in active, "Missing/cyclic project dependency: " + module)
        if module in visited:
            return
        active.add(module)
        for dependency in edges[module]:
            if dependency.startswith("JainFirst."):
                visit(dependency)
        active.remove(module)
        visited.add(module)
    for module in sorted(ROOTS):
        visit(module)
    require(visited == set(edges), "Unreachable extra module in source closure")
    return identity, closure


def verify_dependencies(manifest, directory, closure, identity):
    old = base.verify_legacy_provider(directory, closure)
    progress = read_json(directory / "provenance/dependency-progress.json")
    qualified, fresh = progress["qualified"], progress["fresh"]
    dependencies = set(closure["imports"]) - ROOTS
    require(isinstance(qualified, dict) and isinstance(fresh, list) and fresh == sorted(set(fresh))
            and set(qualified).isdisjoint(fresh) and set(qualified) | set(fresh) == dependencies
            and progress["acceptance"] == "dependency-progress-only", "Dependency qualification does not cover the exact closure")
    require(len(fresh) <= 200, "Too many cold dependency receipts for this scoped lane")
    abi = sha(json.dumps(identity, sort_keys=True).encode())[:32]
    outputs, inputs, originals = {}, {}, set()
    kinds = {"legacy": 0, "cached_fresh": 0, "fresh": len(fresh)}
    for module, qualification in qualified.items():
        evidence = preserved_evidence(directory, manifest["files"], module, qualification)
        originals.update(path.relative_to(directory).as_posix() for path in evidence.values())
        raw = read_json(evidence["receipt"])
        log_hash = qualification["original_log_sha256"]
        if qualification["qualification"] == "all-original-inputs-and-outputs-rehashed":
            kinds["legacy"] += 1
            require(module in old["accepted_modules"], "Legacy module absent from pinned inventory")
            info = old["accepted_modules"][module]
            receipt_name, log_name = info["receipt"], "build/logs/" + module + ".log"
            require(qualification["original_receipt"] == STATE + "/historical/" + receipt_name
                    and qualification["original_log"] == STATE + "/historical/" + log_name
                    and old["files"][receipt_name]["sha256"] == qualification["original_receipt_sha256"]
                    and old["files"][log_name]["sha256"] == log_hash,
                    "Preserved legacy raw evidence is not the pinned original: " + module)
            for kind, original_name in (("receipt", receipt_name), ("log", log_name)):
                entry = qualification["preserved_original_evidence"][kind]
                require(entry["bytes"] == old["files"][original_name]["bytes"],
                        "Preserved original byte count differs from the pinned inventory")
            require(raw["module"] == module and raw["cwd"] == OLD_ROOT and raw["stable"] is True
                    and type(raw["exit_code"]) is int and raw["exit_code"] == 0
                    and raw["source_and_imports_before"] == raw["source_and_imports_after"] == info["source_and_imports"]
                    and raw["compilerDistribution"] == {"release": "v4.36.0", "lean_binary_sha256": COMPILER_HASH}
                    and raw["packageOptions"] == [] and raw["packageConfiguration"] == {}
                    and raw["all_six_artifacts"] is True and raw["log_sha256"] == log_hash
                    and qualification["producer"] == raw["ciExecution"], "Legacy original receipt status/inputs/compiler differs: " + module)
            require(isinstance(raw["ciExecution"], dict) and COMMIT.fullmatch(raw["ciExecution"]["GITHUB_SHA"]),
                    "Legacy compiler invocation has no original producer identity")
            expected_inputs = original_to_host(raw["source_and_imports_before"])
            expected_outputs = original_to_host(raw["artifacts"])
            for name, digest in raw["artifacts"].items():
                archived_name = "unit-vector-flows-lean/" + name[len(OLD_ROOT) + 1:]
                require(old["files"][archived_name]["sha256"] == digest,
                        "Raw original output and pinned artifact inventory disagree: " + module)
            require(qualification["source_sha256"] == closure["source_sha256"][module], "Legacy source hash differs")
        else:
            require(qualification["qualification"] == "all-original-fresh-inputs-outputs-and-log-rehashed",
                    "Unknown dependency qualification method")
            kinds["cached_fresh"] += 1
            root = HOST_ROOT + "/.lean-physical-equation-dependency-progress-4b60/" + module
            require(qualification["original_receipt"] == root + "/original-receipt.json"
                    and qualification["original_log"] == root + "/compiler.log"
                    and raw["schema"] == "physical-equation-original-fresh-dependency-progress-4b60/v1"
                    and raw["module"] == module and raw["identity"] == identity
                    and raw["acceptance"] == "dependency-progress-only"
                    and COMMIT.fullmatch(raw["source_commit"]) and HASH.fullmatch(raw["helper_sha256"])
                    and qualification["source_commit"] == raw["source_commit"]
                    and qualification["producer"] == raw["producer"], "Cached fresh raw envelope differs")
            producer = raw["producer"]
            require(producer["GITHUB_REPOSITORY"] == REPOSITORY and producer["GITHUB_EVENT_NAME"] == "push"
                    and producer["GITHUB_SHA"] == producer["GITHUB_WORKFLOW_SHA"] == raw["source_commit"]
                    and str(producer["GITHUB_RUN_ID"]).isdigit() and str(producer["GITHUB_RUN_ATTEMPT"]).isdigit(),
                    "Cached fresh original producer differs")
            expected_inputs = fresh_record(raw["record"], module, log_hash, abi)
            expected_outputs = raw["record"]["outputs_sha256"]
        require(qualification["inputs_sha256"] == expected_inputs
                and qualification["outputs_sha256"] == expected_outputs, "Qualification rewrote original bindings: " + module)
        artifact_outputs(module, expected_outputs, HOST_ROOT + "/.lake/build/lib/lean/")
        outputs.update(expected_outputs)
        inputs[module] = expected_inputs
    for module in fresh:
        name = "run/dependency-receipts/" + module + ".json"
        log_name = "run/logs/dependency-" + module + ".log"
        record = read_json(directory / name)
        inputs[module] = fresh_record(record, module, manifest["files"][log_name]["sha256"], abi)
        outputs.update(record["outputs_sha256"])
    require({name for name in manifest["files"] if name.startswith("provenance/qualified-originals/")} == originals,
            "Missing/extra preserved original dependency evidence")
    require({name for name in manifest["files"] if name.startswith("run/dependency-receipts/")}
            == {"run/dependency-receipts/" + module + ".json" for module in fresh}, "Fresh dependency receipt scope differs")
    require(len(outputs) == 6 * len(dependencies), "Dependency artifact domains collide or omit companions")
    return outputs, inputs, kinds


def verify_strict(manifest, directory, plan, identity, closure, dependency_outputs):
    strict = read_json(directory / "run/strict-results.json")
    inherited = read_json(directory / "run/strict-inherited.json")
    require(strict["audits"] == [AUDIT] and strict["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Strict receipt audit scope/acceptance differs")
    records = indexed(strict["records"], "module", "strict root")
    require(set(records) == ROOTS and len(records) == 5, "Not exactly five fresh owned strict records")
    require(inherited["owned_roots"] == sorted(ROOTS) and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only", "Borrowed namespace status/scope differs")
    first = records[sorted(ROOTS)[0]]["compiler_command"]
    require(isinstance(first, list) and len(first) == 9, "Malformed strict compiler command")
    run = first[5].split("/strict/", 1)[0]
    require(RUN_PATH.fullmatch(run), "Strict run path is outside this fixed lane")
    prefix = run + "/strict"
    abi = sha(json.dumps(identity, sort_keys=True).encode())[:32]
    borrowed = inherited["borrowed"]
    expected_borrowed = {prefix + name[len(HOST_ROOT + "/.lake/build/lib/lean"):]:
        {"source": name, "sha256": digest} for name, digest in dependency_outputs.items()}
    require(borrowed == expected_borrowed, "Borrowed namespace is not the complete qualified dependency inventory")
    outputs = {name: binding["sha256"] for name, binding in borrowed.items()}
    owned_names, passed = set(), set()
    for row in strict["records"]:
        module = row["module"]
        require(row["status"] == "passed" and type(row["exit_code"]) is int and row["exit_code"] == 0
                and row["inputs_stable"] is True and row["compiler_sha256"] == COMPILER_HASH
                and row["source_sha256"] == plan["source_sha256"][module], "Failed/unstable/wrong-source strict root: " + module)
        tail = ["-DwarningAsError=true", "-j1", "-M10000", "-o", prefix + "/" + module_path(module) + ".olean",
                "-i", prefix + "/" + module_path(module) + ".ilean", HOST_ROOT + "/" + module_path(module) + ".lean"]
        require(row["compiler_command"] == [REAL_COMPILER, *tail]
                and row["command"] == [STATE + "/toolchains/" + abi + "/bin/lean", *tail], "Unchanged strict invocation differs: " + module)
        log_name = "run/logs/" + module + ".log"
        require(manifest["files"].get(log_name, {}).get("sha256") == row["log_sha256"], "Strict log hash differs: " + module)
        declared = artifact_outputs(module, row["outputs_sha256"], "strict/")
        for name, digest in declared.items():
            require(manifest["files"].get("run/" + name, {}).get("sha256") == digest, "Owned output hash differs: " + name)
            owned_names.add("run/" + name)
            outputs[run + "/" + name] = digest
        require(set(closure["imports"][module]) & ROOTS <= passed, "Owned strict roots are not ordered after their imports")
        passed.add(module)
    require(len(owned_names) == 30 and owned_names == {name for name in manifest["files"] if name.startswith("run/strict/")},
            "Owned archive output inventory differs from exactly five times six artifacts")
    return records, outputs, prefix, len(borrowed)


def verify_bundle(manifest, directory, repo, head, run_id, attempt):
    require(manifest["schema"] == "continuation-physical-equation-scoped-evidence-4b60/v1"
            and manifest["source_commit"] == head and manifest["action"] == ACTION
            and manifest["owned_roots"] == sorted(ROOTS) and manifest["audit_roots"] == [AUDIT]
            and manifest.get("diagnostic_only", False) is False
            and manifest["borrowed_dependency_bodies_included"] is False
            and manifest["acceptance"] == "compiler-evidence-only-independent-contract-and-axiom-review-required",
            "Evidence schema/action/source/flags differ; diagnostic packets are not acceptance evidence")
    require(manifest["producer"] == {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(run_id),
        "GITHUB_RUN_ATTEMPT": str(attempt), "GITHUB_SHA": head, "GITHUB_WORKFLOW_SHA": head,
        "GITHUB_EVENT_NAME": "push"}, "Original scoped producer differs from independent run metadata")
    git = GitSources(repo, head)
    try:
        identity, closure = verify_sources(manifest, directory, git, head)
        plan, _ = base.verify_plan(manifest, directory, git, head, identity)
        dependency_outputs, dependency_inputs, kinds = verify_dependencies(manifest, directory, closure, identity)
        records, strict_outputs, prefix, borrowed_count = verify_strict(
            manifest, directory, plan, identity, closure, dependency_outputs)
        packages = {entry["name"] for entry in decode(git.read("lake-manifest.json"))["packages"]}
        shared = {}
        for module, inputs in dependency_inputs.items():
            require(not (set(closure["imports"][module]) & ROOTS), "Nonowned dependency requires an unbuilt owned root")
            base.verify_inputs(inputs, module, closure, identity, dependency_outputs, shared, packages)
        for module, record in records.items():
            base.verify_inputs(record["imports_sha256"], module, closure, identity, strict_outputs,
                          shared, packages, strict_prefix=prefix)
        audit = verify_audit((directory / ("run/logs/" + AUDIT + ".log")).read_bytes(),
                             git.read(module_path(AUDIT) + ".lean"))
        return {"source_commit": head, "run_id": run_id, "run_attempt": attempt, "compiler_sha256": COMPILER_HASH,
                "source_files_checked_against_git": len(git.cache), "project_source_closure": len(closure["imports"]),
                "fresh_owned_roots": 5, "owned_artifact_companions": 30, "strict_inputs_stable": True,
                "borrowed_inventory_files": borrowed_count, "dependency_receipt_methods": kinds,
                "preserved_original_receipts_and_logs_verified": True, "borrowed_dependency_bodies_rehashed": False,
                "audit": audit, "acceptance": "original-evidence-bytes-and-audit-consistency-only; independent-original-contract-review-required"}
    finally:
        git.close()



def undefined_global_references(source, bindings):
    """Check all lexical function scopes, including branches fixtures may not reach."""
    import builtins
    import symtable
    known = set(bindings) | set(vars(builtins))
    missing = set()
    def visit(table):
        if table.get_type() != "module":
            for symbol in table.get_symbols():
                if symbol.is_referenced() and symbol.is_global() and symbol.get_name() not in known:
                    missing.add(symbol.get_name())
        for child in table.get_children():
            visit(child)
    visit(symtable.symtable(source, "<receiver-static-binding-check>", "exec"))
    return sorted(missing)


def self_test(repo):
    """Bounded corruption fixtures; these are not Lean compiler evidence."""
    missing = undefined_global_references(Path(__file__).read_text(), globals())
    require(not missing, "Undefined receiver function globals: " + repr(missing))
    require(undefined_global_references("def probe():\n    return intentionally_missing_binding\n", globals())
            == ["intentionally_missing_binding"], "Static global rejection fixture failed")
    source = (repo / (module_path(AUDIT) + ".lean")).read_bytes()
    scopes = audit_scope(source)
    encoded = json.dumps({"schema": TYPE_SCHEMA, "names": [], "levels": [["zero"]],
                          "expressions": [["sort", 0]], "root": 0, "universe_parameters": []},
                         separators=(",", ":"))
    rows = []
    actual = []
    for name, (owner, kind) in HEADS.items():
        rows.append(("PUBLIC", {"name": name, "module": owner, "kind": kind, "level_parameters": [],
                                 "type_fingerprint": 7, "type_encoding": TYPE_SCHEMA,
                                 "type_roundtrip": True, "type": encoded}))
        actual.append({"name": name, "module": owner, "kind": kind, "private": False,
                       "exported": True, "required_public": True, "type_fingerprint": 7,
                       "axioms": sorted(STD3)})
        if name in BODIES:
            rows.append(("BODY", {"name": name, "module": owner, "body_encoding": TYPE_SCHEMA,
                                   "body_roundtrip": True, "body": encoded}))
    for owner in sorted(OWNERS):
        actual.append({"name": "_private." + owner + ".0.fixture", "module": owner,
                       "kind": "definition", "private": True, "exported": False,
                       "required_public": False, "type_fingerprint": 8, "axioms": []})
    rows.extend(("AXIOMS", row) for row in actual)
    def counts(entries, names):
        return {"declarations": len(entries), "private": sum(r["private"] for r in entries),
                "exported": sum(r["exported"] for r in entries), "required_public": len(names),
                "required_theorems": sum(HEADS[n][1] == "theorem" for n in names),
                "required_definitions": sum(HEADS[n][1] == "definition" for n in names),
                "required_inductives": sum(HEADS[n][1] == "inductive" for n in names)}
    for owner in sorted(OWNERS):
        entries = [r for r in actual if r["module"] == owner]
        rows.append(("ORIGIN", {"module": owner, **counts(entries, scopes[owner]),
                                "distinct_axioms": sorted(STD3)}))
    rows.append(("TOTAL", {"modules": 4, **counts(actual, set(HEADS)),
                            "allowed_axioms": sorted(STD3), "distinct_axioms": sorted(STD3)}))
    def raw(values):
        return "".join("CONTINUATION_PHYSICAL_EQUATION_" + kind + " " + json.dumps(row) + "\n"
                       for kind, row in values).encode()
    require(verify_audit(raw(rows), source)["actual_declarations"] == 20, "Nominal audit fixture failed")
    rejected = []
    def reject(label, operation):
        try:
            operation()
        except (ValueError, KeyError, TypeError, IndexError, json.JSONDecodeError):
            rejected.append(label)
        else:
            raise AssertionError("Corruption accepted: " + label)
    for marker in ("PUBLIC", "BODY", "AXIOMS", "ORIGIN", "TOTAL"):
        changed = copy.deepcopy(rows)
        del changed[next(i for i, (kind, _) in enumerate(changed) if kind == marker)]
        reject("missing " + marker, lambda changed=changed: verify_audit(raw(changed), source))
    changed = copy.deepcopy(rows)
    changed.append(copy.deepcopy(changed[0]))
    reject("duplicate public type", lambda: verify_audit(raw(changed), source))
    for field, value in (("type_roundtrip", False), ("type_encoding", "other"), ("type", encoded[:-1]),
                         ("kind", "definition"), ("module", PREFIX + "Paper"), ("type_fingerprint", 9)):
        changed = copy.deepcopy(rows)
        changed[0][1][field] = value
        reject("public " + field, lambda changed=changed: verify_audit(raw(changed), source))
    changed = copy.deepcopy(rows)
    next(row for kind, row in changed if kind == "AXIOMS")["axioms"].append("sorryAx")
    reject("forbidden recursive axiom", lambda: verify_audit(raw(changed), source))
    changed = copy.deepcopy(rows)
    next(row for kind, row in changed if kind == "AXIOMS")["exported"] = False
    reject("nonexported public head", lambda: verify_audit(raw(changed), source))
    changed = copy.deepcopy(rows)
    del changed[next(i for i, (kind, row) in enumerate(changed) if kind == "AXIOMS" and row["private"])]
    reject("omitted generated/private origin row", lambda: verify_audit(raw(changed), source))
    changed = copy.deepcopy(rows)
    next(row for kind, row in changed if kind == "BODY")["body_roundtrip"] = False
    reject("predicate body roundtrip", lambda: verify_audit(raw(changed), source))
    # Direct provider tests never purport to supply Lean compiler artifacts.
    with tempfile.TemporaryDirectory(prefix="physical-equation-provider-fixture-") as directory:
        archive = Path(directory) / "fixture.zip"
        archive.write_bytes(b"explicit provider fixture; not a Lean artifact")
        head = "1" * 40
        provider = {"id": 123, "expired": False, "name": "continuation-physical-equation-check-4b60-456-1",
                    "size_in_bytes": archive.stat().st_size, "digest": "sha256:" + file_hash(archive),
                    "workflow_run": {"id": 456, "head_sha": head, "head_branch": BRANCH}}
        run = {"id": 456, "run_attempt": 1, "head_sha": head, "head_branch": BRANCH,
               "repository": {"full_name": REPOSITORY}, "path": WORKFLOW,
               "event": "push", "status": "completed", "conclusion": "success"}
        verify_provider(archive, provider, run, 123, 456, 1, head)
        for field, value in (("digest", "sha256:" + "0" * 64), ("size_in_bytes", archive.stat().st_size + 1),
                             ("id", 321), ("name", "foreign"), ("expired", True)):
            changed = copy.deepcopy(provider)
            changed[field] = value
            reject("provider " + field, lambda changed=changed: verify_provider(archive, changed, run, 123, 456, 1, head))
        for field, value in (("head_sha", "2" * 40), ("conclusion", "failure"), ("head_branch", "main"),
                             ("path", ".github/workflows/lean-ci.yml"), ("run_attempt", 2)):
            changed = copy.deepcopy(run)
            changed[field] = value
            reject("producer " + field, lambda changed=changed: verify_provider(archive, provider, changed, 123, 456, 1, head))
    report = {"fixture_only": True, "all_function_globals_checked": True,
              "audit_provider_negative_cases": rejected,
              "lossless_dag": dag.dag_self_test(),
              "common_archive_receiver": "unchanged pinned existing implementation"}
    print("CONTINUATION_PHYSICAL_EQUATION_RECEIVER_SELF_TEST " + json.dumps(report, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    check = modes.add_parser("verify")
    for option in ("archive", "artifact-provider", "producer-run", "output"):
        check.add_argument("--" + option, type=Path, required=True)
    for option in ("artifact-id", "run-id", "attempt"):
        check.add_argument("--" + option, type=int, required=True)
    check.add_argument("--expected-head", required=True)
    check.add_argument("--repo", type=Path, default=Path.cwd())
    check.add_argument("--work-dir", type=Path)
    test = modes.add_parser("self-test")
    test.add_argument("--repo", type=Path, default=Path.cwd())
    args = parser.parse_args()
    if args.mode == "self-test":
        self_test(args.repo.resolve())
        return
    require(not args.output.exists(), "Refusing to overwrite an existing review")
    metadata = {}
    for name in ("artifact_provider", "producer_run"):
        path = getattr(args, name)
        require(path.is_file() and not path.is_symlink() and path.stat().st_size < 4 * 1024**2,
                "Missing, linked or unbounded independent GitHub metadata")
        metadata[name] = path.read_bytes()
    archive_hash = verify_provider(args.archive, decode(metadata["artifact_provider"]), decode(metadata["producer_run"]),
                                   args.artifact_id, args.run_id, args.attempt, args.expected_head)
    with tempfile.TemporaryDirectory(prefix="verify-physical-equation-original-", dir=args.work_dir) as temporary:
        manifest, directory, gzip_hash = base.receive_archive(args.archive, Path(temporary))
        result = verify_bundle(manifest, directory, args.repo.resolve(), args.expected_head, args.run_id, args.attempt)
        require(file_hash(args.archive) == archive_hash, "Original artifact changed during review")
        result.update(schema="continuation-physical-equation-original-artifact-review-4b60/v1",
                      artifact_id=args.artifact_id, original_zip_sha256=archive_hash,
                      original_zip_bytes=args.archive.stat().st_size, original_gzip_sha256=gzip_hash,
                      manifest_sha256=file_hash(directory / "manifest.json"), archive_files=len(manifest["files"]) + 1,
                      independent_provider_json_sha256=sha(metadata["artifact_provider"]),
                      independent_run_json_sha256=sha(metadata["producer_run"]), verifier_sha256=file_hash(__file__),
                      common_receiver_sha256=file_hash(Path(__file__).with_name("verify_continuation_nearby_5f89.py")),
                      type_decoder_sha256=file_hash(Path(__file__).with_name("disc_physical_equation_verify_1da18.py")))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as output:
        output.write(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("CONTINUATION_PHYSICAL_EQUATION_ORIGINAL_EVIDENCE_VERIFIED " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, IndexError, json.JSONDecodeError, base.tarfile.TarError,
            base.zipfile.BadZipFile, EOFError) as error:
        raise SystemExit("VERIFICATION_REJECTED: " + str(error))
