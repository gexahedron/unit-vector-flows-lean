#!/usr/bin/env python3
"""Validate, and only on request publish, the ordinary-boundary build evidence.

This utility never imports the central builder, resolves missing cache entries,
compiles Lean, or changes the build queue.  The default and --validate-only modes
are read-only.  --write requires every guard below, stages a content-addressed
bundle outside git, rechecks all observed files, and publishes the manifest last.
Only the 24 named targets receive fresh strict-compilation credit; inherited
closure information is an explicitly unverified planning inventory.
"""

from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


SCHEMA = "gexahedron.ordinary-boundary-coefficients.evidence/v3"
PREFIX = "JainFirst.Pairwise."
SPECIFICATION_FINALIZED = True  # Exact source/audit contract frozen; strict evidence remains a separate mandatory gate.
EXTENSION_REQUIRED_PUBLIC_COUNT = 75
TARGET_COUNT, ORIGIN_COUNT, AUDIT_COUNT = 24, 19, 4
REQUIRED_PUBLIC_COUNT = 117 + EXTENSION_REQUIRED_PUBLIC_COUNT
TARGET_SUFFIXES = (
    "NativeOrdinaryBrokenBoundaryAudit",
    "NativeOrdinaryBrokenBoundaryFaces",
    "NativeOrdinaryBrokenBoundaryWeights",
    "NativeOrdinaryCorrectionFamily",
    "NativeOrdinaryCorrectionFamilyAllStageCounts",
    "NativeOrdinaryCorrectionFamilyCounts",
    "NativeOrdinaryCurvedAlgebra",
    "NativeOrdinaryCurvedAudit",
    "NativeOrdinaryCurvedBoundary",
    "NativeOrdinaryCurvedConvention",
    "NativeOrdinaryCurvedEndpoint",
    "NativeOrdinaryCurvedPackage",
    "NativeOrdinaryCurvedParity",
    "NativeOrdinaryDiscBoundaryAudit",
    "NativeOrdinaryDiscBoundaryCore",
    "NativeOrdinaryDiscBoundaryFaces",
    "NativeOrdinaryDiscBoundaryGraph",
    "NativeOrdinaryDiscBoundaryMonomials",
    "NativeOrdinaryDiscBoundaryTrine",
    "NativeOrdinaryBrokenBoundaryAllStageWeights",
    "NativeOrdinaryBrokenBoundaryLocalWeights",
    "NativeOrdinaryCurvedLocalBoundary",
    "NativeOrdinaryCurvedLocalEndpoint",
    "NativeOrdinaryCurvedExtensionsAudit",
)
EXPECTED_TARGETS = tuple(PREFIX + name for name in TARGET_SUFFIXES)
ALLOWED_AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
AUDITS = {
    PREFIX + "NativeOrdinaryBrokenBoundaryAudit": {
        "marker": "ORDINARY_BROKEN_BOUNDARY",
        "required": 26,
        "summary": True,
        "owners": tuple(PREFIX + name for name in (
            "NativeOrdinaryCorrectionFamily",
            "NativeOrdinaryCorrectionFamilyCounts",
            "NativeOrdinaryCorrectionFamilyAllStageCounts",
            "NativeOrdinaryBrokenBoundaryWeights",
            "NativeOrdinaryBrokenBoundaryFaces",
        )),
    },
    PREFIX + "NativeOrdinaryDiscBoundaryAudit": {
        "marker": "ORDINARY_DISC_BOUNDARY",
        "required": 35,
        "summary": True,
        "owners": tuple(PREFIX + name for name in (
            "NativeOrdinaryDiscBoundaryCore",
            "NativeOrdinaryDiscBoundaryGraph",
            "NativeOrdinaryDiscBoundaryTrine",
            "NativeOrdinaryDiscBoundaryMonomials",
            "NativeOrdinaryDiscBoundaryFaces",
        )),
    },
    PREFIX + "NativeOrdinaryCurvedAudit": {
        "marker": "ORDINARY_CURVED",
        "required": 56,
        "summary": False,
        "owners": tuple(PREFIX + name for name in (
            "NativeOrdinaryCurvedAlgebra",
            "NativeOrdinaryCurvedParity",
            "NativeOrdinaryCurvedBoundary",
            "NativeOrdinaryCurvedConvention",
            "NativeOrdinaryCurvedEndpoint",
        )),
    },
    PREFIX + "NativeOrdinaryCurvedExtensionsAudit": {
        "marker": "ORDINARY_CURVED_EXTENSIONS",
        "required": EXTENSION_REQUIRED_PUBLIC_COUNT,
        "summary": True,
        "owners": tuple(PREFIX + name for name in (
            "NativeOrdinaryBrokenBoundaryAllStageWeights",
            "NativeOrdinaryBrokenBoundaryLocalWeights",
            "NativeOrdinaryCurvedLocalBoundary",
            "NativeOrdinaryCurvedLocalEndpoint",
        )),
    },
}
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
MARKER = re.compile(r"\b(ORDINARY_[A-Z_]+_(?:AXIOMS|ORIGIN|SUMMARY))\s+(\{.*\})\s*$")


class GuardError(Exception):
    """A missing, stale, inconsistent, or out-of-scope evidence item."""


def require(condition, message):
    if not condition:
        raise GuardError(message)


def canonical(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False,
                       separators=(",", ":"), allow_nan=False) + "\n").encode()


def pretty(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False,
                       indent=2, allow_nan=False) + "\n").encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def json_value(data):
    try:
        return json.loads(data, object_pairs_hook=unique_object,
                          parse_constant=lambda value: (_ for _ in ()).throw(
                              GuardError(f"Non-finite JSON constant: {value}")))
    except (UnicodeError, ValueError) as exc:
        raise GuardError(f"Invalid JSON: {exc}") from exc


def artifacts(olean):
    return (olean, Path(str(olean) + ".private"), Path(str(olean) + ".server"),
            olean.with_suffix(".ir"), olean.with_suffix(".ilean"),
            Path(str(olean.with_suffix(".ir")) + ".sig"))


def strip_comments(text):
    """Remove nested Lean block comments and line comments from the header."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text[i:i + 2] == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text[i:i + 2] == "-/":
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text[i:i + 2] == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "Unclosed Lean block comment")
    return "".join(out)


def direct_imports(text):
    result = []
    for line in strip_comments(text).splitlines():
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        match = re.fullmatch(r"(?:public\s+|private\s+)?(?:meta\s+)?import\s+"
                             r"(?:all\s+)?(.+)", line)
        if match is None:
            break
        names = match.group(1).split()
        require(all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", name) for name in names),
                f"Unsupported import header: {line}")
        result.extend(names)
    return list(dict.fromkeys(result))


def stat_signature(path):
    stat = path.stat()
    return (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)


class ObservedFiles:
    """Content hashes with mutation detection, without retaining artifact bytes."""

    def __init__(self):
        self.observed = {}

    def read(self, path, keep=False):
        path = Path(path)
        try:
            before = stat_signature(path)
            previous = self.observed.get(path)
            if previous is not None:
                require(before == previous[0], f"File changed during validation: {path}")
                if not keep:
                    return previous[1]
            state = hashlib.sha256()
            chunks = [] if keep else None
            with path.open("rb") as handle:
                for block in iter(lambda: handle.read(1024 * 1024), b""):
                    state.update(block)
                    if keep:
                        chunks.append(block)
            after = stat_signature(path)
            require(before == after, f"File changed while being hashed: {path}")
            value = state.hexdigest()
            if previous is not None:
                require(value == previous[1], f"File content changed during validation: {path}")
            self.observed[path] = (after, value)
            return b"".join(chunks) if keep else value
        except OSError as exc:
            raise GuardError(f"Missing or unreadable file: {path}: {exc.strerror}") from exc

    def sha(self, path):
        return self.read(path)

    def text(self, path):
        try:
            return self.read(path, keep=True).decode("utf-8")
        except UnicodeError as exc:
            raise GuardError(f"Non-UTF-8 text: {path}") from exc

    def json(self, path):
        return json_value(self.read(path, keep=True))

    def recheck(self):
        fresh = ObservedFiles()
        for path, (_, expected) in self.observed.items():
            require(fresh.sha(path) == expected, f"File became stale before publication: {path}")


class Collector:
    def __init__(self, base, shared_repo, toolchain):
        self.base, self.shared_repo, self.toolchain = base, shared_repo, toolchain
        self.repo = base / "unit-vector-flows-lean"
        self.build = base / "build"
        self.lean = toolchain / "bin/lean"
        self.configs = [self.repo / name for name in
                        ("lean-toolchain", "lake-manifest.json", "lakefile.toml")]
        self.files = ObservedFiles()
        self.errors = []
        self.targets = {}
        self.audit_results = {}
        self.packages = self.files.json(self.repo / "lake-manifest.json")["packages"]
        require(isinstance(self.packages, list) and self.packages,
                "Pinned package list is missing")
        names = [entry["name"] for entry in self.packages]
        require(len(names) == len(set(names)) and
                all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name) for name in names),
                "Invalid or repeated package name")
        self.roots = [self.repo] + [shared_repo / ".lake/packages" / name for name in names]
        self.outputs = [self.build / "lib/lean"] + [
            self.build / "packages" / name / "lib/lean" for name in names]
        self.shared_outputs = [root / ".lake/build/lib/lean" for root in self.roots[1:]]
        mappings = [(self.repo, "repo"), (self.outputs[0], "build/project"),
                    (toolchain, "toolchain"), (self.build, "build")]
        for name, root, output, cached in zip(names, self.roots[1:], self.outputs[1:],
                                               self.shared_outputs):
            mappings.extend(((cached, "cache/" + name), (root, "dependency/" + name),
                             (output, "build/dependency/" + name)))
        self.path_mappings = sorted(mappings, key=lambda pair: -len(str(pair[0])))

    def normal_path(self, path):
        path = Path(path)
        for root, name in self.path_mappings:
            if path == root:
                return name
            if path.is_relative_to(root):
                return name + "/" + path.relative_to(root).as_posix()
        raise GuardError(f"Unrecognized evidence path: {path}")

    def normalize(self, value):
        if isinstance(value, dict):
            return {self.normalize(key): self.normalize(item) for key, item in value.items()}
        if isinstance(value, list):
            return [self.normalize(item) for item in value]
        if isinstance(value, str) and value.startswith("/"):
            return self.normal_path(value)
        return value

    def normalized_log(self, data):
        text = data.decode("utf-8")
        for root, name in self.path_mappings:
            text = text.replace(str(root), name)
        require("/workspace/scratch/" not in text,
                "Unrecognized absolute scratch path remains in normalized log")
        return text.encode("utf-8")

    def locate(self, module):
        relative = Path(*module.split("."))
        for root, output in zip(self.roots, self.outputs):
            source = (root / relative).with_suffix(".lean")
            if source.is_file():
                olean = (output / relative).with_suffix(".olean")
                # Match the builder's read-time fallback, without creating links.
                if not olean.exists() and not module.startswith(("JainFirst", "TauCeti")):
                    for cached in self.shared_outputs:
                        candidate = (cached / relative).with_suffix(".olean")
                        if all(path.is_file() for path in artifacts(candidate)):
                            olean = candidate
                            break
                return source, olean, root
        builtin = (self.toolchain / "lib/lean" / relative).with_suffix(".olean")
        if builtin.is_file():
            return None, None, None
        raise GuardError(f"Cannot resolve direct import: {module}")

    @staticmethod
    def git(directory, *arguments):
        try:
            result = subprocess.run(["git", "-C", str(directory), *arguments],
                                    capture_output=True, text=True, timeout=20, check=False)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise GuardError(f"Cannot inspect git provenance for {directory}: {exc}") from exc
        require(result.returncode == 0, f"Cannot inspect git provenance for {directory}")
        return result.stdout.strip().splitlines()

    def package_identity(self, entry):
        root = self.shared_repo / ".lake/packages" / entry["name"]
        require(entry.get("type") == "git" and
                re.fullmatch(r"[0-9a-f]{40}", entry.get("rev", "")),
                f"Dependency lacks an immutable git pin: {entry['name']}")
        lines = self.git(root, "rev-parse", "--show-toplevel", "HEAD", "HEAD^{tree}")
        require(len(lines) == 3 and Path(lines[0]).resolve() == root.resolve(),
                f"Wrong dependency checkout root: {entry['name']}")
        require(lines[1] == entry["rev"], f"Dependency HEAD differs from pin: {entry['name']}")
        return lines[1:]

    def environment(self):
        target_list = self.files.text(self.build / "new-targets.txt").splitlines()
        targets = [name.strip() for name in target_list if name.strip()]
        require(len(targets) == 24 and len(set(targets)) == 24 and
                set(targets) == set(EXPECTED_TARGETS),
                "new-targets.txt must contain exactly the 24 reviewed target modules")
        self.release = self.files.text(self.repo / "lean-toolchain").strip().split(":")[-1]
        self.compiler_sha256 = self.files.sha(self.lean)
        dependencies = []
        for entry in self.packages:
            head, tree = self.package_identity(entry)
            root = self.shared_repo / ".lake/packages" / entry["name"]
            package_configs = {}
            for name in (entry.get("manifestFile"), entry.get("configFile"), "lean-toolchain"):
                if name is None:
                    continue
                require(not Path(name).is_absolute() and ".." not in Path(name).parts,
                        f"Invalid dependency configuration path: {entry['name']}")
                path = root / name
                if path.is_file():
                    package_configs[name] = self.files.sha(path)
            dependencies.append({
                "name": entry["name"], "url": entry.get("url"),
                "pinned_revision": entry["rev"], "input_revision": entry.get("inputRev"),
                "inherited_manifest_entry": entry.get("inherited"),
                "checkout_head": head, "commit_tree": tree,
                "manifest_entry_sha256": digest(canonical(entry)),
                "available_configuration_hashes": package_configs,
            })
        self.package_records = sorted(dependencies, key=lambda item: item["name"])
        return {
            "configuration_count": len(self.configs),
            "configuration_hashes": {self.normal_path(path): self.files.sha(path)
                                      for path in self.configs},
            "pinned_dependency_count": len(dependencies),
            "pinned_dependency_records_sha256": digest(canonical(self.package_records)),
            "pinned_dependencies": self.package_records,
            "dependency_scope": "Git pins and checkout HEAD/tree identities are recorded; "
                "full dependency working-tree cleanliness and fresh compilation are not asserted. "
                "The actual current source and all six artifacts of every source-resolved direct "
                "import are checked separately against each target receipt.",
            "compiler": {"toolchain": self.files.text(self.repo / "lean-toolchain").strip(),
                         "release": self.release, "lean_binary_sha256": self.compiler_sha256},
            "builtin_import_scope": "Builtin imports, including Lean, are resolved from the "
                "pinned compiler distribution. The builder receipts do not separately snapshot "
                "their artifacts; no such individual artifact-hash check is claimed.",
        }

    def compare_hashes(self, actual, expected, label):
        require(isinstance(actual, dict), f"{label} is not a hash map")
        missing, extra = set(expected) - set(actual), set(actual) - set(expected)
        mismatch = [path for path in set(actual) & set(expected)
                    if not isinstance(actual[path], str) or not SHA256.fullmatch(actual[path])
                    or actual[path] != expected[path]]
        if missing or extra or mismatch:
            def sample(paths):
                return ", ".join(self.normal_path(path) for path in sorted(paths)[:4])
            raise GuardError(f"{label} is incomplete or stale: missing {len(missing)} "
                             f"[{sample(missing)}]; unexpected {len(extra)} [{sample(extra)}]; "
                             f"hash mismatches {len(mismatch)} [{sample(mismatch)}]")

    def target(self, module):
        receipt_path = self.build / "receipts" / (module + ".json")
        log_path = self.build / "logs" / (module + ".log")
        receipt = self.files.json(receipt_path)
        require(isinstance(receipt, dict), "Receipt is not a JSON object")
        require(receipt.get("module") == module, "Receipt identifies another module")
        require(receipt.get("warningAsError") is True, "No fresh warningAsError=true receipt")
        require(type(receipt.get("exit_code")) is int and receipt["exit_code"] == 0,
                "Strict compilation did not exit successfully")
        require(receipt.get("stable") is True, "Receipt reports changing build inputs")
        require(receipt.get("all_six_artifacts") is True, "Receipt lacks all six output parts")
        require(receipt.get("verificationKind") in {None, "fresh-strict-local-compilation"}
                and "source_receipt" not in receipt,
                "An inherited receipt cannot receive fresh strict-compilation credit")
        source, olean, root = self.locate(module)
        require(root == self.repo, "Fresh target does not resolve to the current repository")
        command = [str(self.lean), "-j1", "-M5000", "-DwarningAsError=true", "-o", str(olean),
                   "-i", str(olean.with_suffix(".ilean")), str(source)]
        require(receipt.get("command") == command and receipt.get("cwd") == str(self.repo),
                "Receipt command/cwd is not the expected fresh strict target compilation")
        require(receipt.get("compilerDistribution") == {
            "release": self.release, "lean_binary_sha256": self.compiler_sha256},
            "Receipt compiler identity is missing or stale")
        before, after = receipt.get("source_and_imports_before"), receipt.get("source_and_imports_after")
        require(isinstance(before, dict) and before == after,
                "Before/after source, configuration, and import snapshots differ")
        imports = direct_imports(self.files.text(source))
        paths = [source, *self.configs]
        builtins = []
        for imported in imports:
            imported_source, imported_olean, _ = self.locate(imported)
            if imported_source is None:
                builtins.append(imported)
            else:
                paths.extend((imported_source, *artifacts(imported_olean)))
        snapshot = {str(path): self.files.sha(path) for path in paths}
        self.compare_hashes(after, snapshot, "Source/configuration/direct-import snapshot")
        outputs = {str(path): self.files.sha(path) for path in artifacts(olean)}
        self.compare_hashes(receipt.get("artifacts"), outputs, "Six output artifacts")
        log = self.files.read(log_path, keep=True)
        require(receipt.get("log_sha256") == digest(log), "Compiler log is missing or stale")
        normalized = self.normalize(receipt)
        normalized["verificationKind"] = "fresh-strict-local-compilation"
        normalized["raw_receipt_sha256"] = self.files.sha(receipt_path)
        normalized["direct_imports"] = imports
        normalized["builtin_imports_without_separate_receipt_artifact_hashes"] = builtins
        normalized_log = self.normalized_log(log)
        return {
            "module": module, "source_sha256": self.files.sha(source),
            "raw_receipt_sha256": self.files.sha(receipt_path), "raw_log_sha256": digest(log),
            "receipt": normalized, "log": normalized_log, "raw_log": log,
            "direct_source_import_count": len(imports) - len(builtins),
            "builtin_imports": builtins,
        }

    def audit(self, module):
        specification = AUDITS[module]
        rows, origins, summaries = [], {}, []
        for line in self.targets[module]["raw_log"].decode("utf-8").splitlines():
            match = MARKER.search(line)
            if match is None:
                require("ORDINARY_" not in line, "Unrecognized or truncated audit marker")
                continue
            marker, encoded = match.groups()
            require(marker in {specification["marker"] + "_" + suffix
                               for suffix in ("AXIOMS", "ORIGIN", "SUMMARY")},
                    "Another audit's marker appears in this target log")
            item = json_value(encoded)
            require(isinstance(item, dict), "Audit marker is not a JSON object")
            if marker.endswith("_AXIOMS"):
                require(set(item) == {"name", "module", "private", "required_public", "axioms"},
                        "Unexpected declaration-audit fields")
                require(isinstance(item["name"], str) and item["name"] and
                        item["module"] in specification["owners"], "Wrong declaration origin")
                require(type(item["private"]) is bool and type(item["required_public"]) is bool,
                        "Invalid declaration-audit flags")
                require(not (item["private"] and item["required_public"]),
                        "A required exported head was marked private")
                axioms = item["axioms"]
                require(isinstance(axioms, list) and all(isinstance(ax, str) for ax in axioms),
                        "Invalid recursive axiom inventory")
                require(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
                        f"Repeated or non-standard recursive axiom in {item['name']}")
                rows.append(item)
            elif marker.endswith("_ORIGIN"):
                owner = item.get("module")
                require(owner in specification["owners"] and owner not in origins,
                        "Repeated or unexpected implementation-origin summary")
                origins[owner] = item
            else:
                summaries.append(item)
        require(set(origins) == set(specification["owners"]),
                "Audit log does not summarize exactly its specified implementation origins")
        require(len({row["name"] for row in rows}) == len(rows),
                "Repeated actual-origin declaration in audit log")
        observed_axioms = sorted({axiom for row in rows for axiom in row["axioms"]})
        required_heads = sorted(row["name"] for row in rows if row["required_public"])
        require(len(required_heads) == specification["required"],
                f"Expected {specification['required']} required exported heads; got {len(required_heads)}")
        output_origins = []
        for owner in sorted(origins):
            inventory = sorted((row for row in rows if row["module"] == owner),
                               key=lambda row: row["name"])
            require(inventory, f"Empty implementation-origin inventory: {owner}")
            count = {"declarations": len(inventory),
                     "private": sum(row["private"] for row in inventory),
                     "required_public": sum(row["required_public"] for row in inventory)}
            origin = origins[owner]
            for key, expected in count.items():
                require(type(origin.get(key)) is int and origin[key] == expected,
                        f"Origin-summary {key} mismatch: {owner}")
            distinct = sorted({axiom for row in inventory for axiom in row["axioms"]})
            if "distinct_axioms" in origin:
                require(sorted(origin["distinct_axioms"]) == distinct,
                        f"Origin-summary recursive axiom mismatch: {owner}")
            output_origins.append({"module": owner, **count, "distinct_axioms": distinct,
                                   "inventory_sha256": digest(canonical(inventory)),
                                   "required_heads": [row["name"] for row in inventory
                                                      if row["required_public"]]})
        summary = {"origins": len(origins), "declarations": len(rows),
                   "private": sum(row["private"] for row in rows),
                   "required_public": len(required_heads), "distinct_axioms": observed_axioms}
        require(len(summaries) == int(specification["summary"]),
                "Missing, repeated, or unexpected overall audit-summary marker")
        if summaries:
            reported = dict(summaries[0])
            require(set(reported) == set(summary), "Unexpected overall audit-summary fields")
            for key in ("origins", "declarations", "private", "required_public"):
                require(type(reported[key]) is int, "Invalid overall audit-summary count")
            require(isinstance(reported["distinct_axioms"], list) and
                    all(isinstance(axiom, str) for axiom in reported["distinct_axioms"]),
                    "Invalid overall audit-summary axiom inventory")
            # Lean's Name.quickLt sorts by name hash, not lexicographically.
            reported["distinct_axioms"] = sorted(reported["distinct_axioms"])
            require(reported == summary, "Overall audit summary disagrees with declaration rows")
        return {"audit_module": module, "summary": summary, "origins": output_origins,
                "allowed_axioms": sorted(ALLOWED_AXIOMS),
                "declaration_inventory": sorted(rows, key=lambda row: (row["module"], row["name"]))}

    def planning_closure(self):
        path = self.build / "current-closure.json"
        if not path.is_file():
            path = self.build / "closure.json"
        nodes = self.files.json(path)
        require(isinstance(nodes, dict) and set(EXPECTED_TARGETS) <= set(nodes),
                "Planning closure does not include all 24 targets")
        visited, pending = set(), list(EXPECTED_TARGETS)
        while pending:
            module = pending.pop()
            if module in visited or module not in nodes:
                continue
            visited.add(module)
            pending.extend(nodes[module]["imports"])
        groups = Counter()
        for module in visited:
            root = Path(nodes[module]["root"])
            groups["repository" if root == self.repo else self.normal_path(root)] += 1
        return {
            "inventory_file": self.normal_path(path), "inventory_sha256": self.files.sha(path),
            "inventory_total_modules": len(nodes), "target_reachable_modules": len(visited),
            "target_reachable_module_names_sha256": digest(canonical(sorted(visited))),
            "target_reachable_by_source_root": dict(sorted(groups.items())),
            "fresh_strict_targets": 24, "remaining_inherited_modules": len(visited) - 24,
            "entire_closure_freshly_compiled": False,
            "entire_closure_current_sources_or_artifacts_verified_by_this_collector": False,
            "scope": "Counts and hashes describe the existing planning import-graph snapshot. "
                "They give no fresh-compilation or current-hash credit to inherited closure "
                "modules. No inherited receipt, log, or compiled artifact is copied.",
        }

    def validate(self):
        require(SPECIFICATION_FINALIZED, "V3 specification is not frozen; no source validation is permitted")
        self.environment_result = self.environment()
        for module in EXPECTED_TARGETS:
            try:
                self.targets[module] = self.target(module)
            except (GuardError, KeyError, TypeError, UnicodeError) as exc:
                self.errors.append({"module": module, "reason": str(exc)})
        for module in AUDITS:
            if module not in self.targets:
                continue
            try:
                self.audit_results[module] = self.audit(module)
            except (GuardError, KeyError, TypeError, UnicodeError) as exc:
                self.errors.append({"module": module, "reason": "Audit: " + str(exc)})
        if len(self.audit_results) == AUDIT_COUNT:
            origins = [origin["module"] for audit in self.audit_results.values()
                       for origin in audit["origins"]]
            rows = [row for audit in self.audit_results.values() for row in audit["declaration_inventory"]]
            heads = [row["name"] for row in rows if row["required_public"]]
            require(len(origins) == len(set(origins)) == 19,
                    "Combined audits must cover exactly 19 distinct implementation origins")
            require(len(heads) == len(set(heads)) == REQUIRED_PUBLIC_COUNT,
                    f"Combined audits must cover exactly {REQUIRED_PUBLIC_COUNT} distinct required exported heads")
            require(len(rows) == len({row["name"] for row in rows}),
                    "Actual-origin declarations overlap across the four audits")
            require(set(origins) == set(EXPECTED_TARGETS) - set(AUDITS) -
                    {PREFIX + "NativeOrdinaryCurvedPackage"},
                    "Implementation origins do not exactly cover the 19 implementation targets")
        if not self.errors:
            require(len(self.targets) == 24 and len(self.audit_results) == AUDIT_COUNT,
                    "Incomplete target or audit collection")
            self.closure = self.planning_closure()
            self.repository_head = self.git(self.repo, "rev-parse", "HEAD")[0]
            self.collector_sha256 = self.files.sha(Path(__file__).absolute())
            self.recheck()
        return not self.errors

    def recheck(self):
        self.files.recheck()
        for entry, recorded in zip(sorted(self.packages, key=lambda item: item["name"]),
                                    self.package_records):
            require(self.package_identity(entry) == [recorded["checkout_head"], recorded["commit_tree"]],
                    f"Dependency identity changed during validation: {entry['name']}")

    def status(self, status):
        return {"status": status, "expected_fresh_targets": 24,
                "validated_fresh_targets": len(self.targets),
                "validated_audits": len(self.audit_results),
                "pending_targets": [module for module in EXPECTED_TARGETS if module not in self.targets],
                "errors": self.errors, "repository_evidence_written": False}

    @staticmethod
    def mathematical_scope():
        return {
            "claim": "Conditional paper-proximal reduction on the same original native objects, "
                "including all-stage correction coefficients and the local geometric base reduction",
            "fixed_data_and_hypotheses": "The same OrdinaryStageFamily P, StageWeight G φ P δ "
                "(hw), RetainedRegular G φ P hw (hRegular), and OriginalLocalPacket "
                "(hPacket) are supplied. They are hypotheses, not constructed by this package. "
                "The local reduction retains exactly the same F, local parameter and δ. "
                "P.final_zero is conditional on FinalDisjoint G and is used on the existing "
                "contradiction route, not as an unconditional regularity/finiteness assertion "
                "for a nonempty zero-Hamiltonian intersection.",
            "coefficient_hypotheses": "Over an arbitrary characteristic-two field, the same "
                "units f must satisfy vertex conservation and the refined endpoint requires "
                "VertexCoefficientSymmetries G φ f explicitly. Only for the already constructed "
                "GenericCirculation.circulation G hb are conservation and the coefficient "
                "automorphisms derived here. No automorphism is asserted for arbitrary units or fields.",
            "all_stage_coefficient_hypotheses": "For each supplied assignment W of retained "
                "frames on the complete original all-stage broken-pair carrier, the general "
                "per-zero attachment uses the original OriginalLocalPacket and its separately "
                "stated AllStripsRegular G φ P hw premise. The latter concerns all proper-stage "
                "strips and is not identified with the endpoint's RetainedRegular premise. "
                "These hypotheses prove the whole carrier finite. One common later neck is "
                "chosen before every supplied numerical bound, right inverse, zero, IsCorrection "
                "clause, coefficient monoid/field and unit assignment. The literal native recovery "
                "and its original quotient are retained. No AllStageCorrectionFamily or proper "
                "field, new zero choice, characteristic-two, finite-subcarrier, class-equality "
                "or weight-equality premise is required. The retained-family corollaries specialize "
                "this theorem; only the named allStageCorrectionFamily specialization additionally "
                "retains its original BaseModelWeightCap and δ < cap.",
            "canonical_counts": "counts stage := originalPacket_retainedRegular_stageCounts "
                "G φ P hw hRegular hPacket stage, with datum definitionally P.data stage; "
                "full native chord and isolated-strip carriers and the original exponents are retained.",
            "three_additional_conditional_geometric_inputs": [
                {"name": "hlocal", "statement": "NativeOrdinaryCurvedLocal.DiagonalCompactification F aL δ",
                 "meaning": "Four diagonal classwise compactification families, one for each "
                    "of the four full local chord labels, each ranging over all original integral "
                    "polygon classes. The interiors are the original native quotient class "
                    "subtypes with inherited topology and actual certified physical index two "
                    "at the retained δ. Boundaries contain every matching isolated-strip pair "
                    "and both entire frozen physical Maslov-two evaluation fibres at the actual "
                    "chord endpoints. The geometric predicate is independent of coefficient "
                    "units and contains no matrix or count identity."},
                {"name": "hcompact", "statement": "∀ stage : Finset E, ∀ hs : stage ≠ ∅, "
                    "BoundaryCompactification G φ P hw hs",
                 "meaning": "For every pair of original full native chords and every integral "
                    "boundary class, a compact Hausdorff one-dimensional manifold with boundary "
                    "on the actual original retained-index-two quotient interior plus its full "
                    "exact class-labelled boundary. The original interior topology is retained "
                    "and its inclusion is open and dense. Boundary points are all pairs of "
                    "isolated strips through full intermediate chords, together with the actual "
                    "lower/upper Maslov-two disc fibres on the full-chord diagonal."},
                {"name": "hcompare", "statement": "∀ stage e, e ∉ stage → "
                    "EdgeComparison ((counts (insert e stage)).differentialOver f) "
                    "((counts stage).differentialOver f)",
                 "meaning": "Adjacent-stage comparison for the actual same-family differentials."},
            ],
            "local_coefficient_scope": "For the same local datum D, matching original isolated "
                "quotient points, retained component data, splice S, inverse family I and "
                "unchanged weight delta >= 0, every regional state of every actual nonlinear "
                "tube with I's original geometric projections has the literal zero-state "
                "preglue class. A radial homotopy fixes both full chord paths and preserves "
                "both complete compact brane edges. The original preglue comparison gives "
                "the component class sum and original native quotient-weight product. The "
                "proof reads no inverse norm bound or norm-by-offset estimate and imposes "
                "no bound relation between the supplied state and I.inverse_bound. The same "
                "OriginalLocalPacket proves finiteness of the entire physical broken-pair "
                "carrier and supplies positivity of the same delta from its actual "
                "PairRegularityAcceptance, so the final same-packet wrappers add no weight "
                "premise. One common neck lies above the supplied start and precedes every "
                "tube, regional state, coefficient field and unit assignment. An exact "
                "native recovery is supplied only by a Strip of the same D/full endpoints "
                "and equality with this literal physical map. Its class or coefficient "
                "identity is not assumed. The original before-datum cap remains with its "
                "selection, and is neither replaced nor strengthened. Coherent corrections, "
                "native recovery, nonstationarity, collars and boundary coverage are not constructed.",
            "baseline_endpoint_preserved": "The original 19-source endpoint still accepts "
                "hbase, hcompact and hcompare. The refined endpoint derives exactly that same "
                "canonical hbase from hlocal and the stated coefficient symmetries; it does "
                "not change the original theorem or substitute another family.",
            "proved_reductions": [
                "The actual boundary-class character gives the original broken-product and disc coefficients.",
                "Classwise compact-one-manifold boundary parity implies the actual curved matrix identity; "
                "the original potential cancellation and vertex conservation imply its square is zero.",
                "The paper matrix is defined by direct counts in its negative-end/positive-end convention "
                "and proved to be the native matrix transpose, with the same maps, classes and coefficients.",
                "The refined generic finite-count graph endpoint follows from hlocal, hcompact "
                "and hcompare for the supplied common data, with no separate base-zero or local "
                "matrix-square premise. Base nonemptiness and the conditional final-stage "
                "Hamiltonian condition are derived from the same P.",
                "Original broken correction strips and extracted minimal discs have their actual "
                "boundary faces, integral labels, and scalar coefficients identified.",
                "For each assignment of retained frames, every supplied correction beyond one "
                "common neck has its literal original quotient class and exponent equal to the "
                "component sums, and its unit/field coefficient equal to the component product, "
                "including the empty stage. No proper-family condition or zero selection is used; "
                "the named all-stage correction family is a specialization.",
                "For each original local splice and every regional state in its actual "
                "nonlinear tube, the full-end and labelled-edge relative homotopy gives "
                "the original class sum and native coefficient product after one common "
                "whole-carrier neck. An exact same-map recovery inherits that identity. "
                "No old correction, inverse-bound comparison, equation or class-equality "
                "premise is used for this homotopy readout.",
                "The packet's N=0 finite-chain identity compares every supplied certified actual "
                "index realization of one local physical orbit at the same δ. No favourable "
                "integer, different weight, arbitrary transport realization or extra cap is assumed.",
                "Existing complete-fibre native support makes off-diagonal local matrix-square "
                "entries zero. One-manifold parity on the four complete diagonal classwise "
                "boundary families gives the original local curved identity. Original physical "
                "potentials give square zero; explicit semilinear symmetry gives zero on every "
                "whole local fibre and, by the existing product transfer, the same base matrix.",
            ],
            "not_established": [
                "Construction of hlocal, hcompact, or hcompare for the supplied data.",
                "An exhaustive geometric boundary/collar or inverse-smoothing theorem.",
                "Existence or construction of the supplied P, hw, hRegular, and hPacket from this package.",
                "An unconditional proof of the Jain conjecture.",
            ],
            "full_action_status_upgrade": False,
            "unconditional_jain_proof": False,
            "standard_three_limit": "The exhaustive actual-origin audits recursively allow only "
                "propext, Classical.choice and Quot.sound, including private/generated declarations, "
                "and verify required exported heads and their declaration kinds. This axiom check "
                "does not discharge theorem hypotheses or establish geometric existence.",
        }

    def publish(self):
        require(not self.errors and len(self.targets) == 24 and len(self.audit_results) == AUDIT_COUNT,
                "Refusing to publish incomplete evidence")
        payload = {}
        target_entries = []
        for module in EXPECTED_TARGETS:
            target = self.targets[module]
            receipt_file, log_file = "receipts/" + module + ".json", "logs/" + module + ".log"
            payload[receipt_file] = pretty(target["receipt"])
            payload[log_file] = target["log"]
            target_entries.append({
                "module": module, "source_sha256": target["source_sha256"],
                "raw_receipt_sha256": target["raw_receipt_sha256"],
                "raw_log_sha256": target["raw_log_sha256"],
                "normalized_receipt": receipt_file, "normalized_log": log_file,
                "direct_source_import_count": target["direct_source_import_count"],
                "builtin_imports": target["builtin_imports"],
            })
        audit_entries = []
        for module in sorted(AUDITS):
            result = self.audit_results[module]
            filename = "audits/" + module + ".json"
            payload[filename] = canonical(result)
            audit_entries.append({"module": module, "summary_file": filename,
                                  **result["summary"]})
        inventory = {name: {"sha256": digest(data), "bytes": len(data)}
                     for name, data in sorted(payload.items())}
        fingerprint = digest(canonical({
            "schema": SCHEMA, "collector_sha256": self.collector_sha256,
            "payload": inventory, "environment": self.environment_result,
            "planning_closure": self.closure,
        }))
        evidence_root = self.repo / "blueprint/evidence/ordinary-boundary-coefficients-v3"
        destination = evidence_root / fingerprint
        manifest_path = self.repo / "blueprint/evidence/ordinary-boundary-coefficients-v3.json"
        require(not evidence_root.is_symlink() and not manifest_path.is_symlink(),
                "Refusing to publish through an evidence symlink")
        if manifest_path.exists():
            old = json_value(manifest_path.read_bytes())
            require(isinstance(old, dict) and old.get("schema") == SCHEMA,
                    "Existing manifest is not owned by this collector")
        manifest = {
            "schema": SCHEMA, "status": "verified",
            "collected_at_utc": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
            "collector_sha256": self.collector_sha256,
            "repository_head_at_collection": self.repository_head,
            "repository_source_identity": "Current contents are identified by file hashes, not by "
                "an assertion that the working tree equals the recorded HEAD.",
            "snapshot_directory": destination.relative_to(self.repo).as_posix(),
            "snapshot_fingerprint": fingerprint,
            "fresh_strict_target_count": 24, "audit_module_count": AUDIT_COUNT,
            "implementation_origin_count": 19, "required_public_head_count": REQUIRED_PUBLIC_COUNT,
            "targetCount": 24, "originCount": 19, "requiredPublicCount": REQUIRED_PUBLIC_COUNT,
            "declarationCount": sum(entry["declarations"] for entry in audit_entries),
            "privateCount": sum(entry["private"] for entry in audit_entries),
            "required_public_heads_by_audit": {AUDITS[module]["marker"]: AUDITS[module]["required"]
                                               for module in sorted(AUDITS)},
            "originating_declaration_count": sum(entry["declarations"] for entry in audit_entries),
            "private_originating_declaration_count": sum(entry["private"] for entry in audit_entries),
            "allowed_recursive_axioms": sorted(ALLOWED_AXIOMS),
            "observed_recursive_axioms": sorted({axiom for entry in audit_entries
                                                 for axiom in entry["distinct_axioms"]}),
            "guard": {
                "all_24_fresh_strict_receipts_accepted": True,
                "all_24_exit_codes_zero": True, "warning_as_error_for_all_24": True,
                "all_before_after_snapshots_equal": True,
                "all_current_source_configuration_and_source_resolved_direct_import_hashes_match": True,
                "all_six_source_resolved_direct_import_artifacts_required": True,
                "all_six_own_output_artifacts_match": True,
                "all_current_log_hashes_match": True,
                "all_four_audit_logs_parsed_and_cross_checked": True,
                "all_19_origins_and_all_required_heads_distinct": True,
                "all_observed_files_rehashed_before_publication": True,
            },
            "environment": self.environment_result, "planning_closure": self.closure,
            "mathematical_scope": self.mathematical_scope(),
            "normalization": "Absolute source/build/compiler roots in copied receipts and logs "
                "are replaced by repo/, dependency/<package>/, build/, cache/<package>/ and "
                "toolchain/ logical prefixes. Original receipt/log SHA256 values are retained. "
                "No compiled artifact or inherited receipt/log is copied.",
            "targets": target_entries, "audits": audit_entries, "files": inventory,
        }
        stage = Path(tempfile.mkdtemp(prefix="ordinary-evidence-staging-", dir=self.build))
        try:
            for name, data in payload.items():
                output = stage / name
                output.parent.mkdir(parents=True, exist_ok=True)
                output.write_bytes(data)
            self.recheck()
            if destination.exists():
                require(destination.is_dir() and not destination.is_symlink(),
                        "Existing content-addressed snapshot is not a directory")
                existing = {path.relative_to(destination).as_posix() for path in destination.rglob("*")
                            if path.is_file()}
                require(existing == set(payload), "Existing snapshot has an unexpected file inventory")
                for name, data in payload.items():
                    require((destination / name).read_bytes() == data,
                            "Existing content-addressed snapshot has different contents")
            else:
                evidence_root.mkdir(parents=True, exist_ok=True)
                os.replace(stage, destination)
            # Publishing this pointer last keeps earlier complete snapshots valid.
            descriptor, temporary = tempfile.mkstemp(prefix=".ordinary-evidence-", suffix=".json",
                                                      dir=manifest_path.parent)
            try:
                with os.fdopen(descriptor, "wb") as handle:
                    handle.write(pretty(manifest))
                os.replace(temporary, manifest_path)
            finally:
                Path(temporary).unlink(missing_ok=True)
        finally:
            if stage.exists():
                shutil.rmtree(stage)
        return manifest_path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--validate-only", action="store_true", help="Read-only validation (the default)")
    modes.add_argument("--write", action="store_true", help="Publish only after every guard passes")
    parser.add_argument("--base", type=Path, default=(Path(__file__).absolute().parents[2] if Path(__file__).parent.name == "v3" else Path(__file__).absolute().parents[1]))
    parser.add_argument("--shared-repo", type=Path,
                        default=Path("/workspace/scratch/5fb2342231f8/unit-vector-flows-lean"))
    parser.add_argument("--toolchain", type=Path,
                        default=Path("/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux"))
    args = parser.parse_args()
    collector = None
    try:
        collector = Collector(args.base.absolute(), args.shared_repo.absolute(), args.toolchain.absolute())
        if not collector.validate():
            print(pretty(collector.status("blocked")).decode(), end="")
            return 1
        result = collector.status("ready-without-publication")
        if args.write:
            manifest = collector.publish()
            result.update(status="published", repository_evidence_written=True,
                          manifest=manifest.relative_to(collector.repo).as_posix())
        print(pretty(result).decode(), end="")
        return 0
    except (GuardError, OSError, KeyError, TypeError, ValueError) as exc:
        result = collector.status("blocked") if collector else {
            "status": "blocked", "repository_evidence_written": False, "errors": []}
        result["errors"].append({"scope": "collector", "reason": str(exc)})
        print(pretty(result).decode(), end="")
        return 1


if __name__ == "__main__":
    sys.exit(main())
