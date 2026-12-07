#!/usr/bin/env python3
"""Independently verify one frozen ordinary-coherent evidence artifact.

This program does not import or execute the hosted verification helpers, invoke
Lean, download anything, or modify the evidence. It requires two trusted inputs
outside the artifact: a source/run freeze independently checked against GitHub,
and raw provider metadata obtained through authenticated GitHub API calls.

Usage:
  python verify-ordinary-coherent-evidence.py --freeze frozen-pins.json \
      --provider provider.json --evidence evidence.zip --report review.json
  python verify-ordinary-coherent-evidence.py --freeze frozen-pins.json \
      --provider provider.json --evidence extracted-directory \
      --archive evidence.zip --report review.json

Freeze schema (ordinary-coherent-independent-freeze/v1): repository,
repository_id, proof_commit, helper_commit, run_id (integer), run_attempt
(integer), workflow_path, compiler_sha256, source_spec_sha256, source_spec
(the full parsed, independently frozen expected-sources.json), helper_sha256
(all 16 repository helper paths -> exact SHA256), changed_project_sources
{baseline_commit, count, sorted_modules_sha256}. The last digest hashes the
sorted changed module names as compact JSON, independently obtained from the
baseline and proof Git trees, not from the artifact's replay policy.

Provider schema (ordinary-coherent-independent-provider/v1): run and artifact
are raw GitHub REST objects. workflow_commit is the raw immutable Git commit
object for the workflow SHA recorded in the evidence; workflow_tree is its
complete recursive Git tree. The commit must be the frozen helper or have it
as a direct parent, and every reviewed helper blob must match that tree. No
moving PR merge reference or nonexistent synthetic-SHA run field is used.

All 78 owned output files are rehashed. Inherited project/output consistency
and recursive source certificates are checked against the exported receipts,
import parser records and bootstrap inventory. Inherited project and official
external cache kernels are not replayed by this offline review.
"""

from __future__ import annotations

import argparse
import base64
from collections import Counter
from contextlib import contextmanager
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import zipfile


BASE = "/workspace/scratch/33b22a72589c"
REPO = BASE + "/unit-vector-flows-lean"
BUILD = BASE + "/build"
LIB = REPO + "/.lake/build/lib/lean/"
LEAN = "/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
STD3 = {"propext", "Classical.choice", "Quot.sound"}
KINDS = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
CONFIG_NAMES = ("lakefile.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")
HELPER_DIR = ".github/scripts/ordinary-coherent/"
WORKFLOW = ".github/workflows/ordinary-coherent-validation.yml"
HELPER_NAMES = {
    "ImportHeaders.lean", "audit_evidence.py", "bootstrap_external.py", "ci_common.py",
    "expected-sources.json", "export_checkpoint.py", "fetch_checkpoint.py", "lean_build.py",
    "package_evidence.py", "prepare_ci.py", "run_validation.py", "source_policy.py",
    "stamp_cache.py", "targets.txt", "verify_imports.py",
}
BIG_MEMORY = {
    "JainFirst.Floer.BoundaryScaleLowerPatchClassExcision",
    "JainFirst.Floer.Cards.TorusAlgebraBaseChange",
    "JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives",
    "JainFirst.Floer.V4.PairExistence.StationaryStripTrace",
}
MEMORY_DIAGNOSTIC = (
    b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: "
    b"excessive memory consumption detected at 'interpreter' "
    b"(potential solution: increase memory consumption threshold)"
)


class Rejected(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Rejected(message)


def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result

    def invalid(value):
        raise Rejected("Non-finite JSON value: " + value)

    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)


def digest_bytes(data):
    return hashlib.sha256(data).hexdigest()


def digest_stream(handle):
    result = hashlib.sha256()
    count = 0
    for data in iter(lambda: handle.read(1024 * 1024), b""):
        result.update(data)
        count += len(data)
    return result.hexdigest(), count


def digest_file(path):
    with path.open("rb") as handle:
        return digest_stream(handle)[0]


def compact_digest(value):
    return digest_bytes(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def is_hash(value, length=64):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(length) + "}", value) is not None


def safe_relative(name):
    need(isinstance(name, str) and name and "\\" not in name
         and all(ord(c) >= 32 for c in name), "Invalid relative artifact path")
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "." not in p.parts
         and str(p) == name and name != ".", "Unsafe relative artifact path: " + name)
    return p


def number(value):
    return type(value) in (int, float) and math.isfinite(value)


def field_time_pair(record, start="started_unix_time", finish="finished_unix_time"):
    a, b = record[start], record[finish]
    need(number(a) and number(b) and 0 < a <= b, "Invalid invocation time interval")
    return a, b


def helper_evidence_path(path):
    if path == WORKFLOW:
        return "helpers/workflow.yml"
    need(path.startswith(HELPER_DIR) and path[len(HELPER_DIR):] in HELPER_NAMES,
         "Unrecognized helper path in trusted freeze")
    return "helpers/" + path[len(HELPER_DIR):]


def validate_freeze(freeze):
    need(freeze["schema"] == "ordinary-coherent-independent-freeze/v1", "Wrong trusted freeze schema")
    need(freeze["repository"] == "gexahedron/unit-vector-flows-lean"
         and freeze["repository_id"] == 1477884363 and freeze["workflow_path"] == WORKFLOW,
         "Wrong trusted repository/workflow")
    need(all(is_hash(freeze[k], 40) for k in ("proof_commit", "helper_commit")), "Unpinned source identity")
    need(all(type(freeze[k]) is int and freeze[k] > 0 for k in ("run_id", "run_attempt")), "Unpinned run identity")
    need(is_hash(freeze["compiler_sha256"]) and is_hash(freeze["source_spec_sha256"]), "Unpinned compiler/specification")
    need(set(freeze["helper_sha256"]) == {HELPER_DIR + name for name in HELPER_NAMES} | {WORKFLOW}
         and all(is_hash(v) for v in freeze["helper_sha256"].values()), "Incomplete 16-helper freeze")
    spec = freeze["source_spec"]
    need(spec["source_commit"] == freeze["proof_commit"], "Freeze proof/specification mismatch")
    need(len(spec["targets"]) == len(set(spec["targets"])) == 13
         and set(spec["files"]) == {m.replace(".", "/") + ".lean" for m in spec["targets"]},
         "Expected exactly 13 frozen roots")
    need(set(spec["configuration_files"]) == {"lean-toolchain", "lakefile.toml", "lake-manifest.json"},
         "Incomplete root configuration freeze")
    need(all(is_hash(v) for v in [*spec["files"].values(), *spec["configuration_files"].values()]),
         "Malformed source/configuration digest")
    need(len(spec["audits"]) == 2, "Expected two exhaustive audits")
    owners = [owner for a in spec["audits"] for owner in a["required_heads"]]
    heads = [(name, kind) for a in spec["audits"] for entries in a["required_heads"].values()
             for name, kind in entries.items()]
    need(len(owners) == len(set(owners)) == 11
         and len(heads) == len({n for n, _ in heads}) == 49
         and Counter(k for _, k in heads) == {"theorem": 43, "definition": 6}, "Wrong 11-origin/49-head freeze")
    need(set(spec["targets"]) == set(owners) | {a["audit_module"] for a in spec["audits"]},
         "Roots do not exactly cover audited owners and audit modules")
    change = freeze["changed_project_sources"]
    need(is_hash(change["baseline_commit"], 40) and type(change["count"]) is int and change["count"] > 0
         and is_hash(change["sorted_modules_sha256"]), "Missing independently frozen changed-source set")
    return spec


def validate_provider(provider, freeze):
    need(provider["schema"] == "ordinary-coherent-independent-provider/v1", "Wrong provider schema")
    run, artifact = provider["run"], provider["artifact"]
    need(run["status"] == "completed" and run["conclusion"] == "success", "Provider run did not succeed")
    need(run["id"] == freeze["run_id"] and run["run_attempt"] == freeze["run_attempt"]
         and run["head_sha"] == freeze["helper_commit"] and run["event"] == "pull_request"
         and run["path"] == freeze["workflow_path"]
         and run["repository"]["full_name"] == freeze["repository"]
         and run["repository"]["id"] == freeze["repository_id"], "Provider run identity differs from trusted freeze")
    need(artifact["expired"] is False and type(artifact["id"]) is int and artifact["id"] > 0
         and artifact["name"] == f"ordinary-coherent-evidence-{freeze['run_id']}-{freeze['run_attempt']}"
         and type(artifact["size_in_bytes"]) is int and 0 < artifact["size_in_bytes"] <= 2_000_000_000,
         "Wrong/expired evidence artifact")
    owner = artifact["workflow_run"]
    need(owner["id"] == freeze["run_id"] and owner["head_sha"] == freeze["helper_commit"]
         and owner["repository_id"] == freeze["repository_id"]
         and owner["head_repository_id"] == freeze["repository_id"], "Artifact producer differs")
    need(isinstance(artifact["digest"], str) and artifact["digest"].startswith("sha256:")
         and is_hash(artifact["digest"][7:]), "Provider did not supply an exact artifact digest")
    commit, tree = provider["workflow_commit"], provider["workflow_tree"]
    need(is_hash(commit["sha"], 40) and (commit["sha"] == freeze["helper_commit"]
         or freeze["helper_commit"] in {p["sha"] for p in commit["parents"]}),
         "Workflow commit is not the helper or its direct merge child")
    need(tree["truncated"] is False and tree["sha"] == commit["tree"]["sha"], "Incomplete/wrong immutable workflow tree")
    entries = {}
    for row in tree["tree"]:
        need(row["path"] not in entries, "Duplicate provider Git tree path")
        entries[row["path"]] = row
    return artifact["digest"][7:], commit["sha"], entries


class Evidence:
    """Stream the authenticated ZIP; optionally bind a separately extracted copy."""

    def __init__(self, path, archive, provider, archive_sha):
        self.directory = path.resolve() if path.is_dir() else None
        self.path = (archive if self.directory is not None else path)
        need(self.path is not None, "An extracted directory also requires its original --archive ZIP")
        self.path = self.path.resolve()
        need(self.path.is_file() and self.path.stat().st_size == provider["artifact"]["size_in_bytes"],
             "Evidence ZIP size differs from provider")
        need(digest_file(self.path) == archive_sha, "Evidence ZIP SHA256 differs from provider")
        self.archive_sha = archive_sha
        self.zip = zipfile.ZipFile(self.path)
        self.members = {}
        names = set()
        total = 0
        for row in self.zip.infolist():
            need(row.filename not in names, "Duplicate ZIP member")
            names.add(row.filename)
            name = row.filename[:-1] if row.is_dir() else row.filename
            safe_relative(name)
            mode = stat.S_IFMT(row.external_attr >> 16)
            need(not row.flag_bits & 1, "Encrypted ZIP member")
            if row.is_dir():
                need(mode in (0, stat.S_IFDIR), "Unsafe ZIP directory type")
                continue
            need(mode in (0, stat.S_IFREG) and 0 <= row.file_size <= 512 * 1024 * 1024,
                 "Unsafe/oversized ZIP member")
            self.members[name] = row
            total += row.file_size
        need(len(names) <= 50000 and total <= 4_000_000_000, "Evidence exceeds bounded inventory")
        self.manifest = self.json("manifest.json")
        need(self.manifest.get("candidate_complete") is True, "Failed/incomplete evidence has no acceptance candidate")
        self.inventory = self.manifest["files"]
        need(isinstance(self.inventory, dict) and "manifest.json" not in self.inventory,
             "Invalid manifest inventory")
        need(set(self.members) == set(self.inventory) | {"manifest.json"}, "Missing/unlisted ZIP files")
        for name, recorded in self.inventory.items():
            safe_relative(name)
            need(set(recorded) == {"bytes", "sha256"} and type(recorded["bytes"]) is int
                 and recorded["bytes"] >= 0 and is_hash(recorded["sha256"]), "Invalid manifest file record")
            need(self.members[name].file_size == recorded["bytes"], "Manifest size differs: " + name)
            with self.zip.open(self.members[name]) as stream:
                observed, count = digest_stream(stream)
            need(observed == recorded["sha256"] and count == recorded["bytes"], "Manifest bytes differ: " + name)
        if self.directory is not None:
            actual = set()
            for root, dirs, files in os.walk(self.directory, followlinks=False):
                for name in dirs + files:
                    p = Path(root) / name
                    mode = p.lstat().st_mode
                    need(not stat.S_ISLNK(mode) and (stat.S_ISDIR(mode) or stat.S_ISREG(mode)),
                         "Nonregular extracted evidence entry")
                for name in files:
                    p = Path(root) / name
                    relative = p.relative_to(self.directory).as_posix()
                    actual.add(relative)
                    need(relative in self.members, "Unlisted extracted file")
                    expected = self.manifest_row(relative)
                    need(p.stat().st_size == expected["bytes"] and digest_file(p) == expected["sha256"],
                         "Extracted file differs from authenticated ZIP: " + relative)
            need(actual == set(self.members), "Incomplete extracted evidence")

    def read(self, name, limit=64 * 1024 * 1024):
        need(name in self.members and self.members[name].file_size <= limit, "Missing/oversized evidence file: " + name)
        return self.zip.read(self.members[name])

    def json(self, name):
        return unique_json(self.read(name))

    def sha(self, name):
        if hasattr(self, "inventory") and name in self.inventory:
            return self.inventory[name]["sha256"]
        return digest_bytes(self.read(name))

    def manifest_row(self, name):
        if name == "manifest.json":
            return {"bytes": self.members[name].file_size, "sha256": self.sha(name)}
        return self.inventory[name]

    def unchanged(self):
        need(digest_file(self.path) == self.archive_sha, "ZIP changed during independent review")


def validate_sources(evidence, freeze, spec, workflow_entries):
    for path, digest in freeze["helper_sha256"].items():
        name = helper_evidence_path(path)
        raw = evidence.read(name)
        need(digest_bytes(raw) == digest, "Frozen helper differs: " + path)
        row = workflow_entries[path]
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        need(row["type"] == "blob" and row["mode"] in {"100644", "100755"} and row["sha"] == blob,
             "Workflow merge tree has different helper bytes: " + path)
    need(evidence.sha("helpers/expected-sources.json") == freeze["source_spec_sha256"]
         and evidence.json("helpers/expected-sources.json") == spec, "Source specification differs from trusted freeze")
    need(evidence.read("helpers/targets.txt").decode().splitlines() == spec["targets"], "Ordered fresh target list differs")
    expected_sources = {**spec["files"], **spec["configuration_files"]}
    need({p for p in evidence.members if p.startswith("proof-source/")} == {"proof-source/" + p for p in expected_sources},
         "Wrong proof source/configuration file set")
    for path, digest in expected_sources.items():
        need(evidence.sha("proof-source/" + path) == digest, "Frozen proof/configuration bytes differ: " + path)
    expected_helpers = {helper_evidence_path(p) for p in freeze["helper_sha256"]}
    need({p for p in evidence.members if p.startswith("helpers/")} == expected_helpers, "Unexpected helper inventory")


def package_options(module, root):
    if root.endswith("/mathlib") and module.split(".")[0] in {"Mathlib", "Archive", "Counterexamples"}:
        return ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
                "-Dweak.linter.unreachableTactic=false", "-Dweak.linter.unnecessarySeqFocus=false",
                "-Dweak.linter.mathlibStandardSet=true", "-Dweak.linter.style.header=true",
                "-Dweak.linter.checkInitImports=true", "-Dweak.linter.allScriptsDocumented=true",
                "-Dweak.linter.style.longFile=1500"]
    if root.endswith("/TauCeti") and module.startswith("TauCeti."):
        return ["-Dweak.linter.mathlibStandardSet=true", "-Dweak.linter.unusedVariables.analyzeTactics=true",
                "-Dweak.linter.style.longFile=1500", "-Dweak.linter.style.longFileDefValue=1500",
                "-Dweak.linter.style.header=true", "-DwarningAsError=true"]
    # TauCeti's root module has the same package options as its descendants.
    if root.endswith("/TauCeti") and module == "TauCeti":
        return package_options("TauCeti.Root", root)
    return []


def artifact_paths(node):
    stem = node["output"][:-len(".olean")]
    return [stem + part for part in PARTS]


class ClosureReview:
    def __init__(self, evidence, freeze, spec, candidate, workflow_sha):
        self.e, self.freeze, self.spec, self.candidate = evidence, freeze, spec, candidate
        self.workflow_sha = workflow_sha
        self.nodes = evidence.json("current-closure.json")
        self.parsed = evidence.json("exact-import-closure.json")
        self.snap = evidence.json("ci-bootstrap/source-config-before.json")
        self.provenance = evidence.json("ci-bootstrap/provenance.json")
        self.external = evidence.json("ci-bootstrap/external-artifacts.json")
        self.project = {}
        self.hashes, self.active = {}, set()
        self.targets = set(spec["targets"])
        self.configs = {REPO + "/" + name: digest for name, digest in spec["configuration_files"].items()}
        need(self.snap == evidence.json("ci-bootstrap/source-config-after.json")
             and all(is_hash(v) for v in self.snap.values()), "Bootstrap source/configuration snapshot changed")
        self.validate_graph()
        self.validate_initial_large_memory_plan()

    def configuration(self, root):
        if root == REPO:
            return {}
        return {root + "/" + name: self.snap[root + "/" + name]
                for name in CONFIG_NAMES if root + "/" + name in self.snap}

    def ci_identity(self, ci, current=False):
        need(all(isinstance(ci[k], str) and re.fullmatch(r"[1-9][0-9]*", ci[k])
                 for k in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")), "Invalid receipt run identity")
        need(is_hash(ci["GITHUB_SHA"], 40) and ci["CONSERVATION_CI_WORKFLOW_SHA"] == ci["GITHUB_SHA"],
             "Receipt workflow identities differ")
        times = field_time_pair(ci)
        if current:
            need(ci["GITHUB_RUN_ID"] == str(self.freeze["run_id"])
                 and ci["GITHUB_RUN_ATTEMPT"] == str(self.freeze["run_attempt"])
                 and ci["GITHUB_SHA"] == self.workflow_sha, "Owned receipt is from another run/workflow")
            need(self.candidate["started_unix"] <= times[0] <= times[1] <= self.candidate["finished_unix"],
                 "Owned invocation lies outside the candidate interval")
        return times

    def validate_graph(self):
        e, p = self.e, self.provenance
        manifest = e.json("proof-source/lake-manifest.json")
        packages = {q["name"]: q for q in manifest["packages"]}
        need(p["status"] == "ready" and p["sources_and_configurations_unchanged"] is True
             and p["external_proof_build_fallback"] is False and p["all_six_external_parts"] is True,
             "External bootstrap is incomplete or used a source-build fallback")
        need(p["compiler"]["lean_sha256"] == self.freeze["compiler_sha256"]
             and p["repository"]["head"] == self.freeze["proof_commit"]
             and p["root_configs"] == self.spec["configuration_files"], "Bootstrap compiler/source/configuration identity differs")
        need(p["helper_sha256"] == e.sha("helpers/bootstrap_external.py")
             and p["builder_sha256"] == e.sha("helpers/lean_build.py")
             and p["target_inventory_sha256"] == e.sha("helpers/targets.txt")
             and p["closure_sha256"] == e.sha("current-closure.json")
             and p["closure_count"] == len(self.nodes)
             and set(p["targets"]) == self.targets, "Bootstrap helper/closure binding differs")
        need(p["ci"]["GITHUB_RUN_ID"] == str(self.freeze["run_id"])
             and p["ci"]["GITHUB_RUN_ATTEMPT"] == str(self.freeze["run_attempt"])
             and p["ci"]["GITHUB_SHA"] == p["ci"]["GITHUB_WORKFLOW_SHA"] == self.workflow_sha,
             "Bootstrap is from another workflow invocation")
        need(set(p["packages"]) == set(packages), "External package inventory differs from pinned manifest")
        for name, q in packages.items():
            recorded = p["packages"][name]
            need(recorded["head"] == recorded["revision"] == q["rev"]
                 and recorded["url"].removesuffix(".git") == q["url"].removesuffix(".git")
                 and is_hash(recorded["tree"], 40), "External package pin differs: " + name)
        need(p["external_artifact_inventory_sha256"] == e.sha("ci-bootstrap/external-artifacts.json")
             and p["external_module_count"] == len(self.external)
             and p["artifact_part_count"] == 6 * len(self.external), "External output inventory binding differs")
        need(self.parsed["schema"] == "ordinary-coherent-exact-import-closure/v1"
             and self.parsed["compiler_sha256"] == self.freeze["compiler_sha256"]
             and self.parsed["parser_sha256"] == e.sha("helpers/ImportHeaders.lean")
             and set(self.parsed["modules"]) == set(self.nodes), "Actual import-parser inventory differs")
        roots = {REPO} | {REPO + "/.lake/packages/" + name for name in packages}
        for module, node in self.nodes.items():
            need(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", module)
                 and set(node) == {"source", "output", "root", "imports"}, "Malformed closure module")
            rel = module.replace(".", "/")
            need(node["root"] in roots and node["source"] == node["root"] + "/" + rel + ".lean"
                 and node["output"] == node["root"] + "/.lake/build/lib/lean/" + rel + ".olean",
                 "Closure source/output path differs: " + module)
            record = self.parsed["modules"][module]
            need(record["source_sha256"] == self.snap[node["source"]], "Parser/bootstrap source differs: " + module)
            need(all(isinstance(row, list) and len(row) == 4 and isinstance(row[0], str)
                     and all(type(flag) is bool for flag in row[1:]) for row in record["imports"]),
                 "Malformed actual import-parser row")
            need([row[0] for row in record["imports"] if row[0] in self.nodes]
                 == [name for name in node["imports"] if name in self.nodes],
                 "Ordered imports/duplicates disagree: " + module)
            for name in [*node["imports"], *(row[0] for row in record["imports"])]:
                need(name in self.nodes or name.split(".")[0] in {"Init", "Lean", "Std", "Lake"},
                     "Unresolved non-core import: " + name)
            if node["root"] == REPO:
                q = e.json("receipts/" + module + ".json")
                self.project[module] = q
            else:
                q = self.external[module]
                need(q["source_sha256"] == record["source_sha256"] and set(q["artifacts"]) == set(PARTS),
                     "External source or six-part set differs: " + module)
                for suffix, path in zip(PARTS, artifact_paths(node)):
                    row = q["artifacts"][suffix]
                    need(row["path"] == path and is_hash(row["sha256"]) and type(row["bytes"]) is int
                         and row["bytes"] >= 0, "External artifact binding differs: " + module)
        need(set(self.external) == set(self.nodes) - set(self.project), "Unexpected external module coverage")
        need(self.reachable(self.targets) == set(self.nodes), "Closure has missing/unreachable modules")
        for path, value in self.configs.items():
            need(self.snap[path] == value, "Bootstrap root configuration hash differs")
        for path, value in self.spec["files"].items():
            need(self.snap[REPO + "/" + path] == value, "Owned parsed source differs from frozen bytes")

    def reachable(self, starts):
        seen, todo = set(), list(starts)
        while todo:
            module = todo.pop()
            if module in seen or module not in self.nodes:
                continue
            seen.add(module)
            todo.extend(self.nodes[module]["imports"])
        return seen

    def source_digest(self, module):
        if module in self.hashes:
            return self.hashes[module]
        need(module not in self.active, "Cycle in source import graph")
        self.active.add(module)
        if module not in self.nodes:
            payload = {"builtin": module, "compiler": self.freeze["compiler_sha256"]}
        else:
            n = self.nodes[module]
            payload = {"module": module, "source": n["source"], "source_sha256": self.snap[n["source"]],
                       "configuration": self.configs, "packageConfiguration": self.configuration(n["root"]),
                       "packageOptions": package_options(module, n["root"]), "compiler": self.freeze["compiler_sha256"],
                       "imports": [[d, self.source_digest(d)] for d in n["imports"]]}
        self.active.remove(module)
        self.hashes[module] = compact_digest(payload)
        return self.hashes[module]

    def certificate(self, module):
        return {"schema": "recursive-source-dag-sha256-v1", "module": module,
                "sha256": self.source_digest(module), "source_modules": len(self.reachable([module]))}

    def child_artifacts(self, module):
        if module in self.project:
            return self.project[module]["artifacts"]
        return {row["path"]: row["sha256"] for row in self.external[module]["artifacts"].values()}

    def input_snapshot(self, module):
        node = self.nodes[module]
        result = {node["source"]: self.snap[node["source"]], **self.configs}
        for child in node["imports"]:
            if child in self.nodes:
                result[self.nodes[child]["source"]] = self.snap[self.nodes[child]["source"]]
                result.update(self.child_artifacts(child))
        return result

    def recipe(self, module, strict, memory):
        n = self.nodes[module]
        return [LEAN, "-j1", "-M" + str(memory), *package_options(module, n["root"]),
                *(["-DwarningAsError=true"] if strict else []), "-o", n["output"], "-i",
                n["output"][:-len(".olean")] + ".ilean", n["source"]]

    def validate_initial_large_memory_plan(self):
        p = self.spec["initial_large_memory_plan"]
        need(p["schema"] == "ordinary-coherent-cold-project-memory/v1"
             and p["source_commit"] == self.freeze["proof_commit"]
             and p["checkpoint_artifact_id"] == self.spec["checkpoint"]["artifact_id"]
             and p["initial_memory_mib"] == 10000 and p["minimum_available_mib"] == 12048,
             "Frozen initial memory plan identity or budget differs")
        record = self.e.json("initial-large-memory-plan-check.json")
        names = record["inherited_success_modules"]
        need(isinstance(names, list) and all(isinstance(m, str) for m in names)
             and names == sorted(set(names))
             and len(names) == p["inherited_success_count"] == self.spec["checkpoint"]["module_count"]
             and compact_digest(names) == p["inherited_success_names_sha256"],
             "Frozen inherited successful inventory differs")
        need(record == {"schema": "ordinary-coherent-cold-memory-admission/v1",
                        "source_commit": self.freeze["proof_commit"],
                        "plan_sha256": compact_digest(p), "inherited_success_modules": names},
             "Initial memory plan check is not bound to the frozen plan")
        self.initial_large_memory = set(p["module_source_sha256"])
        need(self.initial_large_memory == set(self.project) - set(names) - self.targets
             and not self.initial_large_memory & (set(names) | self.targets),
             "Initial memory override touches inherited success or an owned root")
        need(p["module_source_sha256"] == {
            m: self.parsed["modules"][m]["source_sha256"] for m in sorted(self.initial_large_memory)},
             "Initial memory plan source bytes differ")

    def memory(self, module, q):
        baseline = (10000 if module in self.targets or module in BIG_MEMORY or module in self.initial_large_memory else
                    6144 if module == "JainFirst.DiscRotatingFredholm" else 4096)
        if "memoryRetry" not in q:
            return baseline
        r = q["memoryRetry"]
        need(module not in self.targets and baseline < 10000 and q["warningAsError"] is False
             and r["schema"] == "gexahedron.lean-memory-retry/v1"
             and type(r["retry_number"]) is int and r["retry_number"] == 1
             and r["baseline_memory_mib"] == baseline and r["retry_memory_mib"] == 10000,
             "Unapproved memory retry: " + module)
        raw = base64.b64decode(r["failed_receipt_b64"], validate=True)
        log = base64.b64decode(r["failed_log_b64"], validate=True)
        need(len(raw) <= 4 * 1024 * 1024 and len(log) <= 4096
             and digest_bytes(raw) == r["failed_receipt_sha256"]
             and digest_bytes(log) == r["failed_log_sha256"] and log.strip() == MEMORY_DIAGNOSTIC,
             "Retry failure bytes/diagnostic differ")
        first = unique_json(raw)
        need(first["module"] == module and type(first["exit_code"]) is int and first["exit_code"] != 0
             and first["stable"] is True and "memoryRetry" not in first and "verificationKind" not in first
             and first["command"] == self.recipe(module, False, baseline)
             and q["command"] == self.recipe(module, False, 10000), "Retry baseline or second recipe differs")
        for key in ("cwd", "warningAsError", "packageOptions", "packageConfiguration", "compilerDistribution", "environment_sha256"):
            need(first[key] == q[key], "Retry changed " + key)
        need(first["source_and_imports_before"] == first["source_and_imports_after"] == q["source_and_imports_before"]
             and r["failed_ci"] == first["ciExecution"] and r["retry_ci"] == q["ciExecution"], "Retry input/producer identity differs")
        a = self.ci_identity(first["ciExecution"])
        b = self.ci_identity(q["ciExecution"])
        for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "CONSERVATION_CI_WORKFLOW_SHA"):
            need(first["ciExecution"][key] == q["ciExecution"][key], "Retry changed workflow invocation")
        admission = r["admission"]
        need(type(admission["other_workers"]) is int and admission["other_workers"] == 0
             and type(admission["available_memory_mib"]) is int and admission["available_memory_mib"] >= 12048
             and number(admission["unix_time"]) and a[1] <= admission["unix_time"] <= b[0], "Invalid isolated retry admission")
        stem = module + "." + r["failed_receipt_sha256"]
        for key, suffix, raw_value in (("receipt", ".json", raw), ("log", ".log", log)):
            name = "receipts/history/" + stem + suffix
            need(r["history"][key] == {"path": BUILD + "/" + name, "sha256": digest_bytes(raw_value)}
                 and self.e.read(name) == raw_value, "Retry history differs from embedded failure")
        need(("sourceReplay" in first) == ("sourceReplay" in q), "Retry changed certificate presence")
        if "sourceReplay" in q:
            for key in ("kind", "strictInvocation", "before", "after"):
                need(first["sourceReplay"][key] == q["sourceReplay"][key], "Retry changed source certificate")
        return 10000

    def check_receipts(self):
        for module, q in self.project.items():
            n = self.nodes[module]
            need(q["module"] == module and type(q["exit_code"]) is int and q["exit_code"] == 0
                 and q["stable"] is True and q["all_six_artifacts"] is True and "verificationKind" not in q,
                 "Failed/indirect/incomplete project receipt: " + module)
            need(type(q["warningAsError"]) is bool and q["cwd"] == REPO
                 and q["packageOptions"] == [] and q["packageConfiguration"] == {}
                 and q["compilerDistribution"] == {"release": "v4.36.0", "lean_binary_sha256": self.freeze["compiler_sha256"]},
                 "Project compiler/configuration recipe differs: " + module)
            need(q["source_and_imports_before"] == q["source_and_imports_after"] == self.input_snapshot(module),
                 "Project source/direct-child six-output snapshot differs: " + module)
            need(set(q["artifacts"]) == set(artifact_paths(n)) and all(is_hash(v) for v in q["artifacts"].values()),
                 "Project six-output digest inventory differs: " + module)
            need(q["log_sha256"] == self.e.sha("logs/" + module + ".log"), "Compiler log is not receipt-bound: " + module)
            need(q["command"] == self.recipe(module, q["warningAsError"], self.memory(module, q)),
                 "Project compiler invocation differs: " + module)
            self.ci_identity(q["ciExecution"], module in self.targets)
            if module in self.targets:
                need(q["warningAsError"] is True and is_hash(q["environment_sha256"])
                     and "sourceReplay" in q, "Owned target lacks strict fresh invocation: " + module)
                need(self.candidate["target_receipts"][module] == self.e.sha("receipts/" + module + ".json"),
                     "Candidate target receipt digest differs")
                for path, digest in q["artifacts"].items():
                    need(path.startswith(LIB) and self.e.sha("target-artifacts/" + path[len(LIB):]) == digest,
                         "Actual owned output bytes differ: " + module)
        expected = {"target-artifacts/" + path[len(LIB):] for module in self.targets
                    for path in artifact_paths(self.nodes[module])}
        need(len(expected) == 78 and {p for p in self.e.members if p.startswith("target-artifacts/")} == expected,
             "Owned output export is not exactly all 78 files")

    def check_replay(self):
        policy = self.e.json("transitive-source-replay-policy.json")
        pin = self.freeze["changed_project_sources"]
        changes = policy["changed_project_sources"]
        need(policy["schema"] == "forced-transitive-source-replay-v1"
             and policy["baseline_immutable_source"] == pin["baseline_commit"]
             and len(changes) == len(set(changes)) == pin["count"]
             and compact_digest(sorted(changes)) == pin["sorted_modules_sha256"], "Changed-source policy differs from independent Git-tree freeze")
        seeds = set(changes) | self.targets
        need(policy["seeds"] == sorted(seeds), "Replay seeds omit changed sources or fresh roots")
        affected = set()
        dependents = {m: set() for m in self.nodes}
        for module, node in self.nodes.items():
            for child in node["imports"]:
                if child in dependents:
                    dependents[child].add(module)
        todo = list(seeds & self.nodes.keys())
        while todo:
            module = todo.pop()
            if module not in affected:
                affected.add(module)
                todo.extend(dependents[module])
        need(affected <= self.project.keys(), "Changed-source replay unexpectedly crosses external-cache boundary")
        summary = self.candidate["source_replay_validation"]
        need(summary["schema"] == "recursive-source-dag-sha256-v1"
             and summary["policy_sha256"] == self.e.sha("transitive-source-replay-policy.json")
             and summary["affected_count"] == len(affected), "Candidate recursive replay summary differs")
        rows = summary["validated"]
        need(len(rows) == len({r["module"] for r in rows}) == len(affected)
             and {r["module"] for r in rows} == affected, "Missing/duplicated affected replay receipt")
        for row in rows:
            module = row["module"]
            name = "receipts/" + module + ".json"
            q = self.project[module]
            replay = q["sourceReplay"]
            cert = self.certificate(module)
            need(replay["kind"] == "fresh-compiler" and type(replay["strictInvocation"]) is bool
                 and replay["before"] == replay["after"] == row["certificate"] == cert,
                 "Recursive source certificate does not recompute: " + module)
            need(row["receipt"] == BUILD + "/" + name and row["receipt_sha256"] == self.e.sha(name),
                 "Replay summary receipt binding differs")
            start, finish = field_time_pair(replay)
            ci_start, ci_finish = self.ci_identity(q["ciExecution"], module in self.targets)
            need(start == ci_start and ci_finish <= finish
                 and replay["strictInvocation"] == q["warningAsError"], "Replay invocation identity/strictness differs")
            if module in self.targets:
                need(finish <= self.candidate["finished_unix"], "Owned recursive certificate ends after candidate")
        status = self.e.json("replay-status.json")
        need(status["failed"] is False and status["targets"] == self.spec["targets"]
             and status["total"] == status["done"] == len(self.nodes) and status["pending"] == 0
             and status["running"] == [] and status["strict_roots_done"] == sorted(self.targets)
             and status["source_replay_required"] == status["source_replay_done"] == sorted(affected)
             and status["memory_retry_pending"] == status["memory_retry_active"] == [], "Scheduler/replay did not finish completely")
        need(all(row["status"] == "succeeded" for row in status["memory_retries"].values()), "Unsuccessful current-run memory retry")
        return {"closure_modules": len(self.nodes), "project_receipts": len(self.project),
                "external_modules": len(self.external), "affected_certificates_recomputed": len(affected),
                "changed_project_sources": len(changes)}


def independent_audit(evidence, spec, parsed):
    """Reconstruct all counts from raw declaration rows; do not use audit_evidence.py."""
    expected = spec["required_heads"]
    rows = {owner: {} for owner in expected}
    origin_rows, total_rows, all_names = {}, [], set()
    prefixes = {spec["audit_record_prefix"]: "declaration", spec["audit_origin_prefix"]: "origin",
                spec["audit_total_prefix"]: "total"}
    text = evidence.read("logs/" + spec["audit_module"] + ".log").decode("utf-8")
    for line in text.splitlines():
        matches = [(prefix, kind) for prefix, kind in prefixes.items() if prefix + " " in line]
        if not matches:
            continue
        need(len(matches) == 1, "Ambiguous audit log record")
        prefix, kind = matches[0]
        need(line.count(prefix + " ") == 1, "Repeated audit log marker")
        row = unique_json(line.split(prefix + " ", 1)[1])
        if kind == "declaration":
            need(set(row) == {"name", "module", "kind", "private", "required_public", "axioms"}, "Wrong declaration-row schema")
            name, owner = row["name"], row["module"]
            need(owner in rows and isinstance(name, str) and name and name not in all_names
                 and row["kind"] in KINDS and type(row["private"]) is bool
                 and type(row["required_public"]) is bool, "Invalid/duplicate actual-origin declaration")
            need(isinstance(row["axioms"], list) and all(isinstance(a, str) for a in row["axioms"])
                 and len(row["axioms"]) == len(set(row["axioms"])) and set(row["axioms"]) <= STD3,
                 "Unexpected/duplicated recursive axiom in originating declaration")
            wanted_kind = expected[owner].get(name)
            need(row["required_public"] == (wanted_kind is not None), "Required-public flag differs from frozen inventory")
            if wanted_kind is not None:
                need(not row["private"] and row["kind"] == wanted_kind, "Required public head has wrong visibility/kind")
            need(row["private"] == name.startswith("_private."), "Private-name flag disagrees with Lean name")
            all_names.add(name)
            rows[owner][name] = row
        elif kind == "origin":
            need(row["module"] in expected and row["module"] not in origin_rows, "Unknown/duplicate origin total")
            origin_rows[row["module"]] = row
        else:
            total_rows.append(row)
    need(set(origin_rows) == set(expected) and len(total_rows) == 1, "Missing origin or final audit total")
    origins = []
    for owner, required in expected.items():
        declarations = list(rows[owner].values())
        need(declarations and {r["name"] for r in declarations if r["required_public"]} == set(required),
             "Missing frozen public head or complete origin inventory")
        header = parsed["modules"][spec["audit_module"]]["imports"]
        need(any(r[0] == owner and r[1] for r in header)
             and any(r[0] == owner and r[3] for r in header), "Audit owner lacks direct public/import-all coverage")
        wanted = {"module": owner, "declarations": len(declarations),
                  "private": sum(r["private"] for r in declarations), "required_public": len(required),
                  "required_theorems": sum(k == "theorem" for k in required.values()),
                  "required_definitions": sum(k == "definition" for k in required.values()),
                  "distinct_axioms": sorted({a for r in declarations for a in r["axioms"]})}
        observed = origin_rows[owner]
        need(set(observed) == set(wanted) and all(type(observed[k]) is int for k in wanted
             if k not in {"module", "distinct_axioms"}), "Origin total fields/count types differ")
        need(isinstance(observed["distinct_axioms"], list), "Invalid origin axiom union")
        observed = {**observed, "distinct_axioms": sorted(observed["distinct_axioms"])}
        need(observed == wanted, "Origin totals do not reconstruct from all declaration rows")
        origins.append(wanted)
    count_keys = ("declarations", "private", "required_public", "required_theorems", "required_definitions")
    total = {"modules": len(expected), **{k: sum(row[k] for row in origins) for k in count_keys},
             "distinct_axioms": sorted({a for row in origins for a in row["distinct_axioms"]})}
    observed = total_rows[0]
    need(set(observed) == set(total) and all(type(observed[k]) is int for k in total if k != "distinct_axioms")
         and isinstance(observed["distinct_axioms"], list), "Final audit total fields/count types differ")
    need({**observed, "distinct_axioms": sorted(observed["distinct_axioms"])} == total,
         "Final audit total does not reconstruct from originating declarations")
    summary = {"schema": "ordinary-coherent-actual-origin-audit/v1", "origins": origins,
               **{k: total[k] for k in count_keys}, "allowed_recursive_axioms": sorted(STD3),
               "audit_module": spec["audit_module"]}
    return summary, all_names


def verify(evidence, freeze, provider, spec, workflow_sha, workflow_entries):
    manifest = evidence.manifest
    need(manifest["schema"] == "ordinary-coherent-evidence/v1" and manifest["candidate_complete"] is True
         and manifest["source_commit"] == freeze["proof_commit"]
         and manifest["compiler_sha256"] == freeze["compiler_sha256"]
         and manifest["run_id"] == str(freeze["run_id"]) and manifest["run_attempt"] == str(freeze["run_attempt"]),
         "Manifest identity/incomplete candidate differs")
    validate_sources(evidence, freeze, spec, workflow_entries)
    candidate = evidence.json("ordinary-coherent-acceptance-candidate.json")
    need(candidate["schema"] == "ordinary-coherent-hosted-candidate/v1"
         and candidate["status"] == "strict-checks-complete-independent-review-required"
         and candidate["proof_source_commit"] == freeze["proof_commit"]
         and candidate["workflow_commit"] == candidate["workflow_sha"] == workflow_sha
         and candidate["run_id"] == str(freeze["run_id"]) and candidate["run_attempt"] == str(freeze["run_attempt"])
         and candidate["compiler_sha256"] == freeze["compiler_sha256"]
         and candidate["targets"] == spec["targets"] and candidate["owned_source_sha256"] == spec["files"]
         and set(candidate["target_receipts"]) == set(spec["targets"]), "Candidate identity/fresh target set differs")
    field_time_pair(candidate, "started_unix", "finished_unix")
    prep = evidence.json("ci-prepare.json")
    need(prep["proof_source_commit"] == freeze["proof_commit"] and prep["compiler_sha256"] == freeze["compiler_sha256"]
         and prep["files"] == spec["files"] and prep["workflow_commit"] == prep["workflow_sha"] == workflow_sha
         and prep["logical_base"] == BASE and prep["logical_repo"] == REPO and prep["logical_lean"] == LEAN,
         "Prepared checkout/compiler/workflow binding differs")
    need(evidence.json("ci-cache-pin.json") == spec["restore_marker"], "Inherited checkpoint marker differs")
    adoption = evidence.json("checkpoint-adoption.json")
    checkpoint = spec["checkpoint"]
    need(adoption["schema"] == "jain-ordinary-coherent-checkpoint-transport/v2"
         and adoption["metadata_binding"] == "authenticated-outer-zip/v1"
         and adoption["archive_sha256"] == checkpoint["archive_sha256"]
         and adoption["provider_run_attempt"] == checkpoint["run_attempt"]
         and adoption["provider_run_conclusion"] == checkpoint["run_conclusion"]
         and adoption["provider"]["id"] == checkpoint["artifact_id"]
         and adoption["provider"]["digest"] == "sha256:" + checkpoint["archive_sha256"]
         and adoption["uncompressed_bytes"] == checkpoint["uncompressed_bytes"]
         and adoption["appended_inventory_sha256"] == adoption["inventory_sha256"]
         and adoption["total_regular_members"] == adoption["files_verified"] + 1
         and all(is_hash(adoption[k]) for k in ("archive_metadata_sha256", "inventory_sha256", "tar_sha256")),
         "Inherited checkpoint transport identity differs")
    closure = ClosureReview(evidence, freeze, spec, candidate, workflow_sha)
    closure.check_receipts()
    replay = closure.check_replay()
    summaries, names = [], set()
    for audit in spec["audits"]:
        summary, observed = independent_audit(evidence, audit, closure.parsed)
        need(not names & observed, "Originating declaration appears in both audits")
        names.update(observed)
        summaries.append(summary)
    need(evidence.json("audit-summary.json") == summaries == candidate["actual_origin_audit"]
         and evidence.sha("audit-summary.json") == candidate["audit_summary_sha256"],
         "Candidate/audit summaries differ from independently reconstructed raw logs")
    need(sum(len(row["origins"]) for row in summaries) == 11
         and sum(row["required_public"] for row in summaries) == 49
         and sum(row["required_theorems"] for row in summaries) == 43
         and sum(row["required_definitions"] for row in summaries) == 6, "Combined audit coverage differs")
    evidence.unchanged()
    return {"schema": "ordinary-coherent-independent-review/v1", "status": "accepted",
            "proof_commit": freeze["proof_commit"], "helper_commit": freeze["helper_commit"],
            "workflow_commit": workflow_sha, "run_id": freeze["run_id"], "run_attempt": freeze["run_attempt"],
            "artifact_id": provider["artifact"]["id"], "artifact_sha256": evidence.archive_sha,
            "manifest_sha256": evidence.sha("manifest.json"), "manifest_files_verified": len(evidence.inventory),
            "owned_sources": 13, "root_configurations": 3, "helper_files": 16,
            "fresh_strict_targets": 13, "actual_owned_artifact_files_verified": 78,
            "recursive_replay": replay, "audits": summaries,
            "scope": "Independent provider/byte/receipt/recursive-certificate/audit acceptance for the frozen owned targets. All 78 owned outputs were rehashed. Inherited project outputs were cross-checked through source-bound receipt hashes and the authenticated hosted checks; official external caches remain inherited. This review does not itself replay their proof kernels or authorize blueprint promotion."}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--freeze", required=True, type=Path)
    parser.add_argument("--provider", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    parser.add_argument("--archive", type=Path, help="Original provider-authenticated ZIP when --evidence is an extracted directory")
    parser.add_argument("--report", type=Path, help="Write the concise review JSON here; never writes into the evidence")
    args = parser.parse_args()
    sys.setrecursionlimit(30000)
    result, exit_code = None, 0
    try:
        freeze = unique_json(args.freeze.read_bytes())
        spec = validate_freeze(freeze)
        provider = unique_json(args.provider.read_bytes())
        sha, workflow_sha, tree = validate_provider(provider, freeze)
        evidence = Evidence(args.evidence, args.archive, provider, sha)
        result = verify(evidence, freeze, provider, spec, workflow_sha, tree)
        result["verifier_sha256"] = digest_file(Path(__file__))
        result["trusted_freeze_sha256"] = digest_file(args.freeze)
        result["provider_input_sha256"] = digest_file(args.provider)
    except (Rejected, KeyError, TypeError, ValueError, OSError, zipfile.BadZipFile, RecursionError) as error:
        result = {"schema": "ordinary-coherent-independent-review/v1", "status": "rejected",
                  "reason": str(error), "scope": "No acceptance or mathematical status is granted."}
        exit_code = 1
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.report:
        if args.evidence.is_dir():
            need(not args.report.resolve().is_relative_to(args.evidence.resolve()), "Report destination must be outside evidence")
        with args.report.open("x") as handle:
            handle.write(output)
    print(output, end="")
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
