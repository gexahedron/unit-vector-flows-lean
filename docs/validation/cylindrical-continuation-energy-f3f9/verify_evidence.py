#!/usr/bin/env python3
"""Replay the original extracted cylindrical-continuation-energy evidence.

Usage:
  python3 verify_evidence.py --artifact-root EXTRACTED --repo REPOSITORY \
    --expected-source-commit FULL_SHA --output REPORT.json

This verifies the exact scoped workflow's preserved bytes, all eight fresh
compiler receipts, and the complete original exhaustive audit stdout. It does
not compile Lean, contact GitHub, restore a cache, or change the repository.
The original ZIP/provider authenticity and mathematical contract review are
separate. Hosted compiler and nonowned dependency binaries are not included
in this scoped artifact, so their recorded hashes are never described as
locally rehashed bytes. No success report is written after a failed check.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys


REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "astra/cylindrical-continuation-energy-20261210-f3f9"
BASE = "bb6957099011e07b7776e223e38c2c3403485c2c"
ACTION = "cylindrical-continuation-energy"
PREFIX = "JainFirst.Unconditional.CylindricalContinuationEnergy"
PAIRWISE = "JainFirst.Pairwise.NativeCylindricalSelectedComparison"
OWNERS = tuple(PREFIX + "." + s for s in (
    "Core", "Endpoints", "PhysicalArea", "PhysicalAreaRelative",
    "PhysicalAreaSelected", "Bounds", "Paper"))
AUDIT = PREFIX + ".Audit"
ROOTS = frozenset((*OWNERS, AUDIT))
FACETS = frozenset((".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"))
ALLOWED_AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
SCHEMA = "jain-lean-checkpoint-v1"
WORKFLOW = ".github/workflows/cylindrical-continuation-energy-f3f9.yml"
CONTRIBUTION = "ci/lean/contributions/cylindrical-continuation-energy-20261210-f3f9.json"
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PINNED_CONTROLS = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
IDENTITY = {
    "schema": SCHEMA, "platform": "Linux", "architecture": "x86_64",
    "compiler_version": "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit "
                        "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)",
    "compiler_sha256": COMPILER,
    "lake_version": "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)",
    "configuration": {p: PINNED_CONTROLS[p] for p in
                      ("lean-toolchain", "lakefile.toml", "lake-manifest.json")},
}
DAG_DECODER = "docs/validation/continuation-breaking-value-uniqueness-573d/lean_expr_dag_v1.py"
DAG_DECODER_SHA = "8bd6e5cc13519f7c84118eaf1fb8856ab5dee2ce3115c0090707b62288e433ab"
MARKER = "CYLINDRICAL_CONTINUATION_ENERGY_"
MAX_JSON = 128 * 1024**2
REQUIRED_BY_OWNER = {
    "Core": ("exists_energy_bound_of_area_calibration", "exists_uniform_energy_bound_of_finite_fibres"),
    "Endpoints": ("retained_moving_start_chords_finite", "retained_moving_finish_chords_finite"),
    "PhysicalArea": ("physicalAreaLimit_le_of_capped_windows", "energy_le_of_capped_windows"),
    "PhysicalAreaRelative": ("relativePhysicalArea_cappedWindow",
        "selectedRelativeContinuation_energy_le_actualSewnArea_on_ball",
        "selectedRelativeContinuation_energy_le_actualCollaredArea_on_ball"),
    "PhysicalAreaSelected": ("selectedContinuation_energy_le_actualSewnArea_on_ball",
        "selectedContinuation_energy_le_actualCollaredArea_on_ball"),
    "Bounds": ("selectedRelativeContinuation_energy_le_originalDegree_fixed_ends",
        "selectedContinuation_energy_le_originalDegree_fixed_ends",
        "selectedRelativeContinuation_uniform_energy_le_originalDegree",
        "selectedContinuation_uniform_energy_le_originalDegree"),
    "Paper": ("exists_common_cylindrical_continuation_energy_bound",
        "exists_selected_cylindrical_continuation_energy_bound"),
}
REQUIRED = {
    (PREFIX if owner in ("Core", "Endpoints", "PhysicalArea") else PAIRWISE) + "." + name:
    PREFIX + "." + owner
    for owner, names in REQUIRED_BY_OWNER.items() for name in names
}
OWNED_IMPORTS = {
    PREFIX + ".Core": set(), PREFIX + ".Endpoints": set(), PREFIX + ".PhysicalArea": set(),
    PREFIX + ".PhysicalAreaRelative": {PREFIX + ".PhysicalArea"},
    PREFIX + ".PhysicalAreaSelected": {PREFIX + ".PhysicalAreaRelative"},
    PREFIX + ".Bounds": {PREFIX + "." + s for s in
                         ("Core", "Endpoints", "PhysicalAreaRelative", "PhysicalAreaSelected")},
    PREFIX + ".Paper": {PREFIX + ".Bounds"}, AUDIT: set(OWNERS),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def valid_sha(value, length=64):
    return type(value) is str and re.fullmatch(r"[0-9a-f]{" + str(length) + "}", value) is not None


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key: " + key)
        result[key] = value
    return result


def parse_json(raw):
    def reject_constant(value):
        raise ValueError("Nonfinite JSON number: " + value)
    return json.loads(raw, object_pairs_hook=no_duplicate_keys, parse_constant=reject_constant)


def read_json(path):
    require(path.is_file() and path.stat().st_size <= MAX_JSON, "Missing/oversized JSON: " + str(path))
    return parse_json(path.read_bytes())


def exact_keys(value, keys, label):
    require(type(value) is dict and set(value) == set(keys), "Missing/extra " + label + " fields")


def natural(value, label):
    require(type(value) is int and value >= 0, "Invalid nonnegative integer: " + label)


def finite_number(value, label):
    require(type(value) in (float, int) and math.isfinite(value) and value >= 0,
            "Invalid time/duration: " + label)


def unique_strings(value, label):
    require(type(value) is list and all(type(v) is str for v in value)
            and len(value) == len(set(value)), "Invalid/repeated string inventory: " + label)
    return set(value)


def relative_name(name):
    require(type(name) is str and name and "\\" not in name and "\0" not in name,
            "Invalid artifact path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(part not in (".", "..") for part in path.parts), "Unsafe artifact path: " + name)
    return path


def absolute_name(name):
    require(type(name) is str and name and "\\" not in name and "\0" not in name,
            "Invalid recorded absolute path")
    path = PurePosixPath(name)
    require(path.is_absolute() and path.as_posix() == name and ".." not in path.parts,
            "Noncanonical recorded absolute path: " + name)
    return path


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def source_name(module):
    return module.replace(".", "/") + ".lean"


def output_names(module):
    stem = "strict/" + module.replace(".", "/")
    return {stem + suffix for suffix in FACETS}


def check_inventory(root):
    require(root.is_dir() and not root.is_symlink(), "Artifact root must be a real directory")
    inventory = read_json(root / "inventory.json")
    require(type(inventory) is dict and inventory and "inventory.json" not in inventory,
            "Invalid scoped inventory or self-inventory")
    for name, row in inventory.items():
        relative_name(name)
        exact_keys(row, ("sha256", "bytes"), "file inventory")
        require(valid_sha(row["sha256"]), "Invalid inventory SHA256: " + name)
        natural(row["bytes"], name)
    expected_files = set(inventory) | {"inventory.json"}
    expected_dirs = {str(parent) for name in expected_files
                     for parent in PurePosixPath(name).parents if str(parent) != "."}
    files, directories = set(), set()
    for directory, subdirs, names in os.walk(root, followlinks=False):
        for name in subdirs + names:
            path = Path(directory) / name
            relative = path.relative_to(root).as_posix()
            mode = path.lstat().st_mode
            require(not stat.S_ISLNK(mode), "Symlink in extracted evidence: " + relative)
            if stat.S_ISDIR(mode):
                directories.add(relative)
            else:
                require(stat.S_ISREG(mode), "Nonregular extracted evidence: " + relative)
                files.add(relative)
    require(files == expected_files, "Artifact file inventory has missing or extra entries")
    require(directories == expected_dirs, "Artifact directory inventory has missing or extra entries")
    for name, row in inventory.items():
        path = root / name
        require(path.stat().st_size == row["bytes"] and sha_file(path) == row["sha256"],
                "Artifact bytes/hash mismatch: " + name)
    return inventory


def check_sources(root, repo, commit, inventory):
    require(valid_sha(commit, 40), "Expected source commit must be a full lowercase Git SHA")
    require(git(repo, "rev-parse", "--verify", commit + "^{commit}").decode().strip() == commit,
            "Expected source commit is absent or not exact")
    require(git(repo, "merge-base", BASE, commit).decode().strip() == BASE,
            "Expected source does not descend from the original action baseline")
    sources = {source_name(module) for module in ROOTS} | set(PINNED_CONTROLS) | {WORKFLOW, CONTRIBUTION}
    require({name[7:] for name in inventory if name.startswith("source/")} == sources,
            "Wrong exact eight-root source/control archive")
    hashes = {}
    for name in sorted(sources):
        expected = sha_bytes(git(repo, "show", commit + ":" + name))
        current = repo / name
        require(current.is_file() and not current.is_symlink() and sha_file(current) == expected,
                "Current source/control differs from expected commit: " + name)
        require(inventory["source/" + name]["sha256"] == expected,
                "Archived source/control differs from expected commit: " + name)
        if name in PINNED_CONTROLS:
            require(expected == PINNED_CONTROLS[name], "Changed common controller/configuration: " + name)
        hashes[name] = expected
    spec = read_json(root / "source" / CONTRIBUTION)
    require(spec == {"action": ACTION, "roots": list(OWNERS), "audits": [AUDIT]},
            "Original single-action contribution scope changed")
    for module in ROOTS:
        text = (root / "source" / source_name(module)).read_text()
        imports = set(re.findall(r"^(?:public\s+)?import(?:\s+all)?\s+([A-Za-z0-9_.]+)\s*$", text, re.M))
        require(imports & ROOTS == OWNED_IMPORTS[module], "Owned source import contract changed: " + module)
    return hashes


def check_context(root, repo, commit, inventory, sources):
    context = read_json(root / "context.json")
    exact_keys(context, ("schema", "source_commit", "base_commit", "plan", "run_id", "run_attempt",
                        "workflow_sha", "workflow_ref", "build_outcome", "donor_outcome",
                        "restored_cache_key", "acceptance"), "context")
    require(context["schema"] == "cylindrical-continuation-energy-evidence-f3f9/v1"
            and context["source_commit"] == commit and context["base_commit"] == BASE,
            "Wrong scoped evidence/source identity")
    require(context["workflow_sha"] == commit
            and context["workflow_ref"] == REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
            "Wrong executed workflow reference")
    for key in ("run_id", "run_attempt"):
        require(type(context[key]) is str and re.fullmatch(r"[1-9][0-9]*", context[key]),
                "Invalid recorded hosted " + key)
    require(context["build_outcome"] == "success" and context["donor_outcome"] in ("success", "failure")
            and type(context["restored_cache_key"]) is str, "Build failed or workflow context is incomplete")
    require(context["acceptance"] ==
            "Compiler evidence only; exhaustive audit and original-contract review remain separate.",
            "Unexpected producer acceptance claim")
    plan = read_json(root / "plan.json")
    exact_keys(plan, ("schema", "action", "base", "comparison_base", "source_commit", "roots", "audits",
                     "whole_project", "source_sha256", "changed_paths"), "plan")
    require(plan == context["plan"] == read_json(root / "run/plan.json"), "Context/root/run plan mismatch")
    require(plan["schema"] == SCHEMA and plan["action"] == ACTION and plan["base"] == BASE
            and plan["comparison_base"] == BASE and plan["source_commit"] == commit
            and plan["roots"] == sorted(ROOTS) and plan["audits"] == [AUDIT]
            and plan["whole_project"] is False, "Wrong exact eight-root plan")
    require(plan["source_sha256"] == {m: sources[source_name(m)] for m in ROOTS},
            "Plan source SHA256 inventory differs")
    changed = git(repo, "diff", "--no-renames", "--name-only", BASE, commit, "--").decode().splitlines()
    require(plan["changed_paths"] == changed, "Planned changed paths differ from exact source commit")
    latest = read_json(root / "latest.json")
    exact_keys(latest, ("run", "status"), "latest run")
    require(latest["status"] == "strict-roots-passed-review-required", "Latest run did not pass fresh checks")
    remote_run = absolute_name(latest["run"])
    require(remote_run.parent.name == "runs" and remote_run.parent.parent.name == ".lean-ci"
            and re.fullmatch(r"[0-9]+", remote_run.name), "Wrong original run path")
    summary = read_json(root / "run/summary.json")
    exact_keys(summary, ("schema", "identity", "plan", "started_unix", "status", "acceptance",
                        "finished_unix", "elapsed_seconds", "exit_code"), "run summary")
    require(summary["schema"] == SCHEMA and summary["plan"] == plan and summary["identity"] == IDENTITY
            and summary["status"] == latest["status"] and summary["exit_code"] == 0
            and type(summary["exit_code"]) is int and summary["acceptance"] == "none",
            "Run summary/ABI/compiler/configuration did not pass exactly")
    require(sha_bytes(json.dumps(summary["identity"], sort_keys=True).encode())[:32] == ABI,
            "Exact native ABI mismatch")
    for key in ("started_unix", "finished_unix", "elapsed_seconds"):
        finite_number(summary[key], key)
    require(summary["finished_unix"] >= summary["started_unix"], "Run summary times reversed")
    expected_files = {"context.json", "plan.json", "latest.json"}
    expected_files |= {"source/" + name for name in sources}
    expected_files |= {"run/" + name for name in
                       ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")}
    expected_files |= {"run/logs/incremental.log", "run/logs/fresh-driver.log"}
    for module in ROOTS:
        expected_files.add("run/logs/" + module + ".log")
        expected_files |= {"run/" + name for name in output_names(module)}
    donor_files = {name for name in ("donor-run.json", "donor-artifact.json") if name in inventory}
    require(set(inventory) == expected_files | donor_files, "Unexpected or missing preserved run files")
    if context["donor_outcome"] == "success":
        require(len(donor_files) == 2, "Successful donor lacks its preserved metadata")
        donor = read_json(root / "donor-run.json")
        artifact = read_json(root / "donor-artifact.json")
        donor_sha = "b14a17d1d2d8d0c93267080b0a2d1d783ad6c969"
        require(donor.get("id") == 48140773657 and donor.get("head_sha") == donor_sha
                and donor.get("head_repository", {}).get("full_name") == REPOSITORY
                and donor.get("path") == ".github/workflows/lean-ci.yml"
                and donor.get("status") == "completed" and donor.get("conclusion") == "success",
                "Recorded successful donor run differs")
        require(artifact.get("id") == 16206578058 and artifact.get("name") == "lean-checkpoint-1"
                and artifact.get("expired") is False
                and artifact.get("workflow_run", {}).get("id") == 48140773657
                and artifact["workflow_run"].get("head_sha") == donor_sha
                and artifact.get("digest") ==
                "sha256:c4f5c6be8facc7b1edd67d45f6d8d816cbedfe9690ecff89a7bb388cf370e802",
                "Recorded successful donor artifact differs")
    return context, plan, summary, remote_run


def check_strict(root, inventory, plan, summary, remote_run):
    strict = read_json(root / "run/strict-results.json")
    exact_keys(strict, ("records", "audits", "acceptance"), "strict results")
    require(strict["audits"] == [AUDIT] and strict["acceptance"] ==
            "compiler-results-only-independent-audit-review-required", "Wrong strict audit/acceptance scope")
    require(type(strict["records"]) is list and len(strict["records"]) == 8,
            "Missing or repeated eight-root fresh receipts")
    inherited = read_json(root / "run/strict-inherited.json")
    exact_keys(inherited, ("owned_roots", "borrowed", "inputs_stable", "acceptance"), "inherited inventory")
    require(inherited["owned_roots"] == sorted(ROOTS) and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only" and type(inherited["borrowed"]) is dict,
            "Owned/inherited inventory did not remain stable")
    fresh, remote_repo = remote_run / "strict", remote_run.parents[2]
    gate = remote_repo / ".lean-ci/toolchains" / ABI / "bin/lean"
    owned_paths = {str(fresh / (module.replace(".", "/") + suffix)): (module, "strict/" + module.replace(".", "/") + suffix)
                   for module in ROOTS for suffix in FACETS}
    stems = {PurePosixPath(module.replace(".", "/")) for module in ROOTS}
    for name, row in inherited["borrowed"].items():
        path = absolute_name(name)
        require(path.is_relative_to(fresh), "Borrowed path outside the fresh namespace")
        relative = path.relative_to(fresh)
        require(relative.parts[0] == "JainFirst" or relative.name.startswith("JainFirst."),
                "Unexpected borrowed project namespace")
        require(not any(relative.parent == stem.parent and relative.name.startswith(stem.name + ".")
                        for stem in stems), "An owned output was inherited")
        exact_keys(row, ("source", "sha256"), "borrowed facet")
        require(valid_sha(row["sha256"]) and absolute_name(row["source"]) ==
                remote_repo / ".lake/build/lib/lean" / relative, "Wrong borrowed facet source/hash")
    seen, seen_imports, root_report = set(), {}, {}
    owned_import_count = borrowed_import_count = other_import_count = 0
    compiler_paths = set()
    for record in strict["records"]:
        exact_keys(record, ("module", "status", "exit_code", "command", "compiler_command", "compiler_sha256",
                            "source_sha256", "imports_sha256", "inputs_stable", "started_unix",
                            "elapsed_seconds", "log_sha256", "outputs_sha256"), "fresh record")
        module = record["module"]
        require(module in ROOTS and module not in seen, "Unexpected/repeated fresh root")
        require(record["status"] == "passed" and type(record["exit_code"]) is int and record["exit_code"] == 0
                and record["inputs_stable"] is True and record["compiler_sha256"] == COMPILER
                and record["source_sha256"] == plan["source_sha256"][module], "Fresh root failed or changed: " + module)
        command = record["compiler_command"]
        require(type(command) is list and len(command) == 9 and all(type(v) is str for v in command),
                "Malformed compiler command")
        compiler = absolute_name(command[0])
        require(compiler.name == "lean" and compiler.parent.name == "bin", "Wrong compiler executable")
        compiler_paths.add(str(compiler))
        stem = module.replace(".", "/")
        require(command[1:] == ["-DwarningAsError=true", "-j1", "-M10000", "-o",
                str(fresh / (stem + ".olean")), "-i", str(fresh / (stem + ".ilean")),
                str(remote_repo / source_name(module))], "Wrong fresh source/namespace/compiler flags: " + module)
        require(record["command"] == [str(gate), *command[1:]], "Gate/compiler argument mismatch: " + module)
        for key in ("started_unix", "elapsed_seconds"):
            finite_number(record[key], module + ":" + key)
        require(summary["started_unix"] <= record["started_unix"] <= summary["finished_unix"]
                and record["started_unix"] + record["elapsed_seconds"] <= summary["finished_unix"] + 1,
                "Fresh record lies outside its run")
        outputs = record["outputs_sha256"]
        require(type(outputs) is dict and set(outputs) == output_names(module), "Wrong six output companions: " + module)
        for name, digest in outputs.items():
            require(valid_sha(digest) and inventory["run/" + name]["sha256"] == digest,
                    "Fresh output companion changed: " + name)
        log = "run/logs/" + module + ".log"
        require(valid_sha(record["log_sha256"]) and inventory[log]["sha256"] == record["log_sha256"],
                "Original complete compiler log changed: " + module)
        imports = record["imports_sha256"]
        require(type(imports) is dict and imports, "Missing original imported-facet inventory")
        imported_owned = {}
        for name, digest in imports.items():
            path = absolute_name(name)
            require(valid_sha(digest), "Invalid imported-facet digest")
            if name in seen_imports:
                require(seen_imports[name] == digest, "Imported facet changed across strict roots")
            seen_imports[name] = digest
            suffix_matches = [owner for owner in ROOTS if "/" + owner.replace(".", "/") + "." in name]
            if suffix_matches:
                require(name in owned_paths, "Owned import used a stale or unexpected facet: " + name)
                owner, relative = owned_paths[name]
                require(owner in seen, "Owned import was not freshly checked earlier: " + owner)
                require(digest == inventory["run/" + relative]["sha256"], "Fresh owned import bytes differ")
                imported_owned.setdefault(owner, set()).add(relative)
                owned_import_count += 1
            elif name in inherited["borrowed"]:
                require(digest == inherited["borrowed"][name]["sha256"], "Borrowed import hash differs from stable inventory")
                borrowed_import_count += 1
            else:
                require(not path.is_relative_to(fresh) and "/JainFirst/" not in name
                        and not path.name.startswith("JainFirst."), "Unaccounted project imported facet: " + name)
                other_import_count += 1
        require(OWNED_IMPORTS[module] <= set(imported_owned), "A direct owned import has no fresh receipt binding")
        for owner, imported in imported_owned.items():
            require(imported == output_names(owner), "Incomplete six-facet owned import binding: " + owner)
        root_report[module] = {"source_sha256": record["source_sha256"], "log_sha256": record["log_sha256"],
            "outputs_sha256": outputs, "earlier_owned_imports": sorted(imported_owned),
            "import_facets": len(imports), "elapsed_seconds": record["elapsed_seconds"]}
        seen.add(module)
    require(seen == ROOTS and len(compiler_paths) == 1, "Fresh root/compiler inventory differs")
    return root_report, {"unique_recorded_import_facets": len(seen_imports),
        "owned_import_facet_occurrences_rehashed": owned_import_count,
        "borrowed_project_facet_occurrences_matched_to_stable_inventory": borrowed_import_count,
        "other_recorded_import_facet_occurrences": other_import_count,
        "recorded_stable_borrowed_facets": len(inherited["borrowed"]),
        "hosted_compiler_binary_locally_rehashed": False,
        "nonowned_dependency_binaries_locally_rehashed": False,
        "basis": "The exact pinned unchanged controller recorded positive source/import/inherited postchecks. "
                 "Only the 48 owned output companions are present and independently rehashed here."}


def load_decoder(repo, commit):
    path = repo / DAG_DECODER
    require(path.is_file() and not path.is_symlink() and sha_file(path) == DAG_DECODER_SHA
            and sha_bytes(git(repo, "show", commit + ":" + DAG_DECODER)) == DAG_DECODER_SHA,
            "Pinned independent expression-DAG decoder changed")
    spec = importlib.util.spec_from_file_location("cylindrical_energy_expr_dag_v1", path)
    require(spec is not None and spec.loader is not None, "Missing independent DAG decoder loader")
    module = importlib.util.module_from_spec(spec)
    old = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec.loader.exec_module(module)
    finally:
        sys.dont_write_bytecode = old
    return module.LeanExprDAG()


def check_audit(root, repo, commit):
    dag = load_decoder(repo, commit)
    axioms, types, definitions, origins = {}, {}, {}, {}
    required_types = {}
    total, pending, phase, owner_index = None, None, None, 0
    audit_log = root / ("run/logs/" + AUDIT + ".log")
    require(audit_log.stat().st_size > 0, "Empty original exhaustive audit stdout")
    with audit_log.open("r", encoding="utf-8", newline="") as stream:
        for line_number, line in enumerate(stream, 1):
            require(line.endswith("\n"), "Truncated final audit line")
            if not line.strip():
                continue
            require(total is None, "Extra audit stdout after final total")
            require(line.startswith(MARKER), "Unexpected non-audit stdout at line " + str(line_number))
            label, separator, payload = line[len(MARKER):].partition(" ")
            require(bool(separator), "Malformed audit marker")
            row = parse_json(payload)
            if label == "EXPR_NODE":
                require(pending is not None and phase in ("type", "body"), "Expression node outside a semantic body")
                dag.add(row)
                continue
            if label == "AXIOMS":
                require(owner_index < 7 and (pending is None or phase == "done"), "Incomplete previous declaration")
                exact_keys(row, ("name", "module", "kind", "private", "exported", "required_public", "unsafe",
                                 "partial", "type_fingerprint", "axioms"), "axiom audit row")
                name = row["name"]
                require(type(name) is str and name and name not in axioms and row["module"] == OWNERS[owner_index],
                        "Duplicate/foreign/out-of-order actual-origin declaration")
                require(row["kind"] in ("definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"),
                        "New axiom or unknown declaration kind")
                for key in ("private", "exported", "required_public", "unsafe", "partial"):
                    require(type(row[key]) is bool, "Invalid audit Boolean: " + key)
                require(not row["unsafe"] and not row["partial"], "Unsafe or partial implementation declaration")
                require(row["private"] == name.startswith("_private."), "Private-name classification differs")
                require(row["required_public"] == (name in REQUIRED), "Required public-head flag differs")
                if name in REQUIRED:
                    require(row["module"] == REQUIRED[name] and row["kind"] == "theorem"
                            and row["exported"] and not row["private"], "Wrong required public head/origin/kind")
                natural(row["type_fingerprint"], "type fingerprint")
                require(unique_strings(row["axioms"], "recursive axioms") <= ALLOWED_AXIOMS,
                        "Unexpected recursive implementation axiom")
                axioms[name], pending, phase = row, name, "type"
            elif label in ("PUBLIC", "PRIVATE_TYPE"):
                exact_keys(row, ("name", "module", "kind", "private", "exported", "required_public", "level_parameters",
                                 "type_fingerprint", "type", "type_expr"), "full type audit row")
                require(pending == row["name"] and phase == "type" and pending not in types,
                        "Repeated or unpaired full elaborated type")
                base = axioms[pending]
                for key in ("name", "module", "kind", "private", "exported", "required_public", "type_fingerprint"):
                    require(row[key] == base[key] and type(row[key]) is type(base[key]), "Type/axiom metadata differs: " + key)
                require((label == "PUBLIC") == base["exported"], "Exported/private type marker differs")
                unique_strings(row["level_parameters"], "universe parameters")
                rendered = row["type"]
                require(type(rendered) is str and rendered and "⋯" not in rendered, "Missing or abbreviated full type")
                dag.root(row["type_expr"], pending, "type_expr", require_closed=True)
                if pending in REQUIRED:
                    required_types[pending] = dict(row)
                types[pending] = {k: v for k, v in row.items() if k != "type"}
                types[pending].update(type_bytes=len(rendered.encode()), type_sha256=sha_bytes(rendered.encode()))
                phase = "body" if base["kind"] == "definition" else "done"
            elif label == "DEFINITION":
                exact_keys(row, ("name", "module", "private", "body_fingerprint", "body", "body_expr"), "definition audit row")
                require(pending == row["name"] and phase == "body" and pending not in definitions,
                        "Repeated or unpaired originating definition body")
                base = axioms[pending]
                require(row["module"] == base["module"] and type(row["private"]) is bool
                        and row["private"] == base["private"], "Definition/origin metadata differs")
                natural(row["body_fingerprint"], "definition fingerprint")
                rendered = row["body"]
                require(type(rendered) is str and rendered and "⋯" not in rendered, "Missing or abbreviated definition body")
                dag.root(row["body_expr"], pending, "body_expr", require_closed=True)
                definitions[pending] = {k: v for k, v in row.items() if k != "body"}
                definitions[pending].update(body_bytes=len(rendered.encode()), body_sha256=sha_bytes(rendered.encode()))
                phase = "done"
            elif label == "ORIGIN":
                exact_keys(row, ("module", "declarations", "private", "exported", "required_public", "distinct_axioms"),
                           "origin summary")
                require(owner_index < 7 and phase == "done" and row["module"] == OWNERS[owner_index],
                        "Incomplete/repeated/out-of-order implementation origin")
                owner = row["module"]
                members = [r for r in axioms.values() if r["module"] == owner]
                observed = set().union(*(set(r["axioms"]) for r in members))
                expected = {"declarations": len(members), "private": sum(r["private"] for r in members),
                    "exported": sum(r["exported"] for r in members),
                    "required_public": sum(value == owner for value in REQUIRED.values())}
                for key, value in expected.items():
                    natural(row[key], key)
                    require(row[key] == value, "Wrong exact origin count: " + key)
                require(members and unique_strings(row["distinct_axioms"], "origin axioms") == observed,
                        "Wrong origin recursive axiom union")
                origins[owner] = row
                owner_index += 1
                pending, phase = None, None
            elif label == "TOTAL":
                exact_keys(row, ("raw_expression_format", "expr_dag_nodes", "expr_dag_roots", "origins", "declarations",
                                 "private", "exported", "required_public", "printed_types", "printed_definition_bodies",
                                 "allowed_axioms", "distinct_axioms"), "final audit total")
                require(owner_index == 7 and pending is None, "Premature audit total")
                total = row
            else:
                raise ValueError("Unknown exhaustive audit marker: " + label)
    require(total is not None and set(required_types) == set(REQUIRED), "Missing final audit or any of 17 required types")
    require(set(types) == set(axioms), "A private/generated/originating type was omitted")
    require(set(definitions) == {name for name, row in axioms.items() if row["kind"] == "definition"},
            "A private/generated/originating definition body was omitted")
    expected = {"origins": 7, "declarations": len(axioms), "private": sum(r["private"] for r in axioms.values()),
        "exported": sum(r["exported"] for r in axioms.values()), "required_public": 17,
        "printed_types": len(types), "printed_definition_bodies": len(definitions),
        "expr_dag_roots": len(types) + len(definitions)}
    for key, value in expected.items():
        natural(total[key], key)
        require(total[key] == value, "Wrong exhaustive final count: " + key)
    observed = set().union(*(set(row["axioms"]) for row in axioms.values()))
    require(unique_strings(total["allowed_axioms"], "allowed axioms") == ALLOWED_AXIOMS
            and unique_strings(total["distinct_axioms"], "final axioms") == observed
            and total["raw_expression_format"] == "lean-expr-dag-v1", "Wrong final axiom/expression inventory")
    graph = dag.finish(total["expr_dag_nodes"], total["expr_dag_roots"], require_closed=True)
    return {"total": total, "origins": origins, "recursive_axioms": axioms, "types": types,
            "definition_bodies": definitions, "required_public_full_types": required_types,
            "expression_dag": graph, "independent_decoder_sha256": DAG_DECODER_SHA}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact-root", type=Path, required=True)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--expected-source-commit", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    require(not args.artifact_root.is_symlink(), "Artifact root must not be a symlink")
    root, repo, destination = args.artifact_root.resolve(), args.repo.resolve(), args.output.resolve()
    require(not destination.is_relative_to(root), "Report must be outside the preserved evidence tree")
    require(not destination.exists(), "Report destination already exists; preserve the earlier report")
    inventory = check_inventory(root)
    inventory_sha = sha_file(root / "inventory.json")
    sources = check_sources(root, repo, args.expected_source_commit, inventory)
    context, plan, summary, remote_run = check_context(root, repo, args.expected_source_commit, inventory, sources)
    roots, dependencies = check_strict(root, inventory, plan, summary, remote_run)
    audit = check_audit(root, repo, args.expected_source_commit)
    require(check_inventory(root) == inventory and sha_file(root / "inventory.json") == inventory_sha,
            "Preserved evidence changed during verification")
    require(check_sources(root, repo, args.expected_source_commit, inventory) == sources,
            "Current source/control changed during verification")
    report = {
        "schema": "cylindrical-continuation-energy-evidence-verification-f3f9/v1",
        "status": "verified-scoped-compiler-and-exhaustive-audit-evidence",
        "scope": "Extracted original artifact integrity, source binding, eight fresh roots, 48 owned companions, "
                 "and complete actual-origin/type/definition/recursive-axiom audit; mathematical contract review is separate.",
        "source_commit": args.expected_source_commit, "repository": REPOSITORY,
        "recorded_producer": {key: context[key] for key in
                              ("run_id", "run_attempt", "workflow_sha", "workflow_ref", "build_outcome", "donor_outcome")},
        "provider_and_original_zip_authenticity_independently_verified": False,
        "artifact": {"inventory_sha256": inventory_sha, "payload_files": len(inventory),
                     "payload_bytes": sum(row["bytes"] for row in inventory.values()),
                     "all_preserved_files_rehashed_twice": True},
        "source_control_sha256": sources, "compiler_identity": summary["identity"], "native_abi": ABI,
        "fresh_roots": roots, "fresh_owned_output_companions_rehashed": 48,
        "dependency_evidence": dependencies, "audit": audit,
        "complete_audit_log": inventory["run/logs/" + AUDIT + ".log"],
        "verifier_sha256": sha_file(Path(__file__).resolve()),
        "lean_compilation_performed_by_this_verifier": False,
    }
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("x", encoding="utf-8") as stream:
        json.dump(report, stream, indent=2, sort_keys=True, ensure_ascii=False)
        stream.write("\n")
    print(json.dumps({"status": report["status"], "source_commit": args.expected_source_commit,
                      "fresh_roots": 8, "fresh_companions": 48, "audit_total": audit["total"],
                      "report": str(destination)}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        print("Evidence verification FAILED: " + str(error), file=sys.stderr)
        sys.exit(1)
