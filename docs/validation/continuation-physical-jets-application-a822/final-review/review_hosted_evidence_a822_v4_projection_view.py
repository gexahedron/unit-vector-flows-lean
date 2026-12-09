#!/usr/bin/env python3
"""Review authentic hosted a822 evidence without executing Lean or mutating sources.

The fixed proof revision owns exactly twelve implementations and ApplicationAudit.
Archive hashes, source commitments, common-checker receipts, input inventories,
actual output facets and actual emitted audit records are checked separately.
Passing this helper is compiler-evidence review, not mathematical acceptance.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

PROOF = "e5c73b8dd1ce617983554552d2610fa97e990345"
CONTROLLER = "251a6509ae5ad8a470f965a1a6faaa5f8b52b843"
RUN_ID = 48356443837
JOB_ID = 148490844075
CORE = "4848456843782382b90792591314deb333c6749e"
NAMESPACE = "JainFirst.Unconditional.ContinuationJets."
IMPLEMENTATIONS = [NAMESPACE + name for name in [
    "CentralRecovery", "CentralFixed", "CentralMoving", "CentralPaperGeometry",
    "CoherentFamilies", "CompactApplication", "EndpointEquation", "EndpointJets",
    "EndpointPaperGeometry", "Paper", "PaperClosedLabels", "RetainedFamilies",
]]
AUDIT = NAMESPACE + "ApplicationAudit"
OWNED = sorted(IMPLEMENTATIONS + [AUDIT])
ACTION = "continuation-maps--breaking-physical-jets"
CONTRIBUTION = "ci/lean/contributions/continuation-physical-jets-application-a822.json"
CORE_CONTRIBUTION = "ci/lean/contributions/continuation-physical-jets-115850.json"
WORKFLOW = ".github/workflows/continuation-jets-application-check-a822.yml"
WORKFLOW_BLOB = "b45afd968111ffd792f47464dec88d27b10e1189"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
HELPERS = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
}
CONFIGS = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
STD3 = {"propext", "Classical.choice", "Quot.sound"}
# Lean 4.36 generates Prop-valued structure projections as theorems and
# exports their normal module view as axiomInfo. These twelve dependency
# views are separate from the exhaustive owned-declaration axiom gate.
DEPENDENCY_FIELD_KINDS = {
    "JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.smooth": "axiom",
    "JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.boundary": "axiom",
    "JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.ends": "axiom",
    "JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.limits": "axiom",
    "JainFirst.Floer.ContinuationStrip.map": "definition",
    "JainFirst.Floer.ContinuationStrip.atOutput": "axiom",
    "JainFirst.Floer.ContinuationStrip.atInput": "axiom",
    "JainFirst.Floer.ContinuationStrip.atLower": "axiom",
    "JainFirst.Floer.ContinuationStrip.atUpper": "axiom",
    "JainFirst.Floer.ContinuationStrip.smooth": "axiom",
    "JainFirst.Floer.ContinuationStrip.equation": "axiom",
    "JainFirst.Floer.ContinuationStrip.finiteEnergy": "axiom"
}
DEPENDENCY_PROJECTION_SOURCES = {
    "JainFirst/Unconditional/ContinuationSmoothRecovery/Interfaces.lean": "0a39045d0061d40e3a1eb712d28db8bdcc6c62a30fe8a78a2213375ae41aa908",
    "JainFirst/Floer/ContinuationCore.lean": "c2294d791b65eaff5c7777537f5ffac9c66f037791c9866258ea1909648012a6"
}
MARKER = "CONTINUATION_PHYSICAL_JETS_APPLICATION_"
SHA = re.compile(r"[0-9a-f]{64}\Z")
MOD = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*\Z")


class ReviewError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise ReviewError(message)


def digest_bytes(value):
    return hashlib.sha256(value).hexdigest()


def digest_stream(stream):
    h = hashlib.sha256()
    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
        h.update(chunk)
    return h.hexdigest()


def module_path(module):
    require(bool(MOD.fullmatch(module)), "Invalid module name: " + module)
    return module.replace(".", "/") + ".lean"


def safe_relative(name):
    p = PurePosixPath(name)
    return bool(name) and not p.is_absolute() and ".." not in p.parts and "\\" not in name


def imports(source):
    """Read the Lean import header, discarding nested comments."""
    out, i, depth = [], 0, 0
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            i += 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif source[i] == '"':
            out.append('"')
            i += 1
            while i < len(source):
                char = source[i]
                out.append(char)
                i += 1
                if char == "\\" and i < len(source):
                    out.append(source[i])
                    i += 1
                elif char == '"':
                    break
        else:
            out.append(source[i])
            i += 1
    require(depth == 0, "Unterminated source comment")
    result = []
    for line in "".join(out).splitlines():
        line = line.strip()
        if not line or line in ("module", "prelude"):
            continue
        match = re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)", line)
        if not match:
            break
        for module in match.group(1).split():
            require(bool(MOD.fullmatch(module)), "Unsupported import header: " + line)
            result.append(module)
    return sorted(set(result))


class GitSources:
    """Read immutable Git blobs in one bounded-memory batch process."""
    def __init__(self, repo):
        self.repo = Path(repo)
        self.env = {**os.environ, "GIT_NO_LAZY_FETCH": "1"}
        self.process = subprocess.Popen(
            ["git", "-C", str(self.repo), "cat-file", "--batch"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            env=self.env)
        self.hashes = {}
        self.small = {}

    def command(self, *args):
        p = subprocess.run(["git", "-C", str(self.repo), *args],
                           capture_output=True, env=self.env)
        require(p.returncode == 0, "Git source lookup failed: " + " ".join(args))
        return p.stdout

    def read(self, commit, path):
        require(safe_relative(path), "Unsafe Git source path")
        key = commit + ":" + path
        if key in self.small:
            return self.small[key]
        self.process.stdin.write((key + "\n").encode())
        self.process.stdin.flush()
        header = self.process.stdout.readline().decode().strip().split()
        require(len(header) == 3 and header[1] == "blob",
                "Immutable source blob unavailable: " + key)
        size = int(header[2])
        require(0 <= size <= 64 * 1024**2, "Unexpectedly large requested source blob")
        content = self.process.stdout.read(size)
        require(len(content) == size and self.process.stdout.read(1) == b"\n",
                "Truncated Git blob: " + key)
        self.hashes[key] = digest_bytes(content)
        if path in [CONTRIBUTION, CORE_CONTRIBUTION, module_path(AUDIT), *CONFIGS, *HELPERS]:
            self.small[key] = content
        return content

    def sha(self, commit, path):
        key = commit + ":" + path
        if key not in self.hashes:
            self.read(commit, path)
        return self.hashes[key]

    def close(self):
        self.process.stdin.close()
        self.process.wait()


class EvidenceArchive:
    """Stream ZIP entries; never extract executable or compiler content."""
    def __init__(self, path, expected_sha):
        self.path = Path(path)
        with self.path.open("rb") as f:
            self.sha256 = digest_stream(f)
        require(bool(SHA.fullmatch(expected_sha)) and self.sha256 == expected_sha,
                "Artifact ZIP digest differs from the independently supplied digest")
        self.zip = zipfile.ZipFile(self.path)
        files = []
        seen = set()
        for item in self.zip.infolist():
            require(safe_relative(item.filename), "Unsafe ZIP path: " + item.filename)
            require(item.filename not in seen, "Duplicate ZIP path")
            seen.add(item.filename)
            mode = item.external_attr >> 16
            require(not stat.S_ISLNK(mode), "ZIP symlink is prohibited")
            require(not item.flag_bits & 1, "Encrypted ZIP entry is prohibited")
            if not item.is_dir():
                require(stat.S_IFMT(mode) in (0, stat.S_IFREG), "ZIP special file is prohibited")
                files.append(item.filename)
        inventories = [x for x in files if x.endswith("file-inventory.json")]
        require(len(inventories) == 1, "Expected exactly one artifact file inventory")
        self.prefix = inventories[0][:-len("file-inventory.json")]
        require(all(name.startswith(self.prefix) for name in files), "Files outside evidence root")
        self.files = {name[len(self.prefix):]: name for name in files}
        self.digests = {}
        inventory = self.json("file-inventory.json")
        require(inventory.get("proof_commit") == PROOF, "Inventory proof commit mismatch")
        expected = inventory["files_sha256"]
        require(set(self.files) == set(expected) | {"file-inventory.json"},
                "Artifact inventory omits files or names absent files")
        for name, value in expected.items():
            require(safe_relative(name) and bool(SHA.fullmatch(value)), "Invalid inventory entry")
            require(self.sha(name) == value, "Artifact member digest mismatch: " + name)

    def open(self, name):
        require(name in self.files, "Missing artifact member: " + name)
        return self.zip.open(self.files[name])

    def read(self, name, maximum=64 * 1024**2):
        with self.open(name) as stream:
            data = stream.read(maximum + 1)
        require(len(data) <= maximum, "Metadata member exceeds review memory bound: " + name)
        return data

    def json(self, name):
        return json.loads(self.read(name))

    def sha(self, name):
        if name not in self.digests:
            with self.open(name) as stream:
                self.digests[name] = digest_stream(stream)
        return self.digests[name]


def source_expectations(git):
    spec = json.loads(git.read(PROOF, CONTRIBUTION))
    require(spec["action"] == ACTION and spec["roots"] == IMPLEMENTATIONS
            and spec["audits"] == [AUDIT], "Immutable contribution ownership changed")
    core = json.loads(git.read(CORE, CORE_CONTRIBUTION))
    require(len(core["roots"]) == 11 and len(core["audits"]) == 1, "Old-core scope changed")
    require(not set(core["roots"] + core["audits"]) & set(OWNED), "Old core overlaps ownership")
    require(git.read(PROOF, CORE_CONTRIBUTION) == git.read(CORE, CORE_CONTRIBUTION),
            "Old-core contribution changed")
    core_hashes = {}
    for module in core["roots"] + core["audits"]:
        path = module_path(module)
        require(git.sha(PROOF, path) == git.sha(CORE, path), "Old-core source changed: " + module)
        core_hashes[path] = git.sha(CORE, path)
    for path, expected in HELPERS.items():
        require(git.sha(PROOF, path) == expected, "Common checker/helper changed: " + path)
    closure, edges = {}, {}

    def visit(module):
        if module in closure:
            return
        path = module_path(module)
        content = git.read(PROOF, path)
        closure[module] = digest_bytes(content)
        edges[module] = imports(content.decode())
        for dep in edges[module]:
            if dep == "JainFirst" or dep.startswith("JainFirst."):
                visit(dep)

    for module in OWNED:
        visit(module)
    audit = git.read(PROOF, module_path(AUDIT)).decode()
    tick = chr(96)
    required = re.findall(r"\(" + tick + r"([^,]+),\s*" + tick
                          + r"([^,]+),\s*\"(theorem|definition)\"\)", audit)
    require(len(required) == 44 and len({x[0] for x in required}) == 44,
            "Expected forty-four immutable audit public heads")
    require({x[1] for x in required} == set(IMPLEMENTATIONS), "Audit head ownership mismatch")
    require(sum(x[2] == "definition" for x in required) == 10, "Expected ten contract definitions")
    dep_section = audit.split("let dependencyContractFields : Array Name := #[", 1)[1]
    dep_section = dep_section.split("]\n", 1)[0]
    dependency_fields = re.findall(tick + r"([A-Za-z0-9_.]+)", dep_section)
    require(len(dependency_fields) == len(set(dependency_fields)) == 12,
            "Expected twelve dependency fields")
    require(set(dependency_fields) == set(DEPENDENCY_FIELD_KINDS),
            "Exact imported projection view inventory changed")
    for path, digest in DEPENDENCY_PROJECTION_SOURCES.items():
        require(git.sha(PROOF, path) == digest, "Original projection structure source changed: " + path)
    tree = git.command("rev-parse", PROOF + "^{tree}").decode().strip()
    tracked = set(git.command("ls-tree", "-r", "--name-only", "-z", PROOF).decode().split("\0"))
    tracked.discard("")
    return {
        "proof_commit": PROOF, "proof_tree": tree, "implementation_roots": IMPLEMENTATIONS,
        "audit_roots": [AUDIT], "owned_roots": OWNED, "core_source_sha256": core_hashes,
        "source_sha256": closure, "project_source_count": len(closure),
        "source_closure_commitment_sha256": digest_bytes(json.dumps(closure, sort_keys=True).encode()),
        "required_public": {name: {"module": owner, "kind": kind} for name, owner, kind in required},
        "contract_names": {name for name, _, kind in required if kind == "definition"},
        "dependency_fields": set(dependency_fields), "tracked_paths": tracked,
        "manifest_sha256": git.sha(PROOF, CONTRIBUTION),
        "audit_source_sha256": git.sha(PROOF, module_path(AUDIT)),
        "configuration_sha256": {p: git.sha(PROOF, p) for p in CONFIGS},
    }


def verify_plan(plan, expected):
    require(plan["source_commit"] == PROOF and plan["action"] == ACTION,
            "Plan source/action mismatch")
    require(plan["roots"] == OWNED and plan["audits"] == [AUDIT], "Plan must own exactly 12+1 roots")
    require(plan["whole_project"] is False and plan["changed_paths"] == [], "Unscoped plan")
    require(set(plan["source_sha256"]) == set(OWNED), "Plan source inventory mismatch")
    require(all(plan["source_sha256"][m] == expected["source_sha256"][m] for m in OWNED),
            "Plan source digest mismatch")


def incremental_diagnostics(archive, prefix):
    """Keep useful failures without materializing duplicate large driver logs."""
    path = prefix + "/logs/incremental.log"
    result = {"log": path, "present": path in archive.files, "messages": [],
              "failed_modules": [], "message_count": 0, "omitted_message_count": 0,
              "reported_successful_owned": [], "reported_failed_owned": []}
    if path not in archive.files:
        return result
    result["log_sha256"] = archive.sha(path)
    failures = set()
    successful = set()
    active = None
    pattern = re.compile(r"(JainFirst(?:/[A-Za-z0-9_']+)+)\.lean:([0-9]+):([0-9]+):\s*(.*)")
    build_pattern = re.compile(r"\b(Built|Replayed|Building)\s+(JainFirst[A-Za-z0-9_.']+)")
    with archive.open(path) as raw:
        stream = io.TextIOWrapper(raw, encoding="utf-8", errors="replace")
        for line in stream:
            if MARKER in line:
                active = None
                continue
            build = build_pattern.search(line)
            if build and build[2] in OWNED:
                if build[1] in {"Built", "Replayed"} and "✔" in line:
                    successful.add(build[2])
                elif build[1] == "Building" and "✖" in line:
                    failures.add(build[2])
            match = pattern.search(line)
            if not match:
                if active is not None:
                    if build or line.startswith(("trace:", "info:", "error: Lean exited")):
                        active = None
                    elif len(active["context"]) < 16000:
                        active["context"] += line[:16000 - len(active["context"])]
                    else:
                        active["context_truncated"] = True
                continue
            module = match[1].replace("/", ".")
            severity = "error" if "error:" in line[:match.start()].lower() else "diagnostic"
            if severity == "error":
                failures.add(module)
            result["message_count"] += 1
            if len(result["messages"]) < 500:
                message = match[4]
                active = {
                    "module": module, "line": int(match[2]), "column": int(match[3]),
                    "severity": severity, "message": message[:4000],
                    "message_truncated": len(message) > 4000,
                    "context": "", "context_truncated": False,
                }
                result["messages"].append(active)
            else:
                result["omitted_message_count"] += 1
                active = None
    result["failed_modules"] = sorted(failures)
    result["reported_successful_owned"] = sorted(successful)
    result["reported_failed_owned"] = sorted(failures & set(OWNED))
    result["without_reported_incremental_result"] = sorted(set(OWNED) - failures - successful)
    return result


def audit_output(archive, path, expected):
    required = expected["required_public"]
    public, contracts, fields, axioms, origins = {}, {}, {}, {}, {}
    totals = []
    maximum_line = 128 * 1024**2
    with archive.open(path) as raw:
        stream = io.TextIOWrapper(raw, encoding="utf-8", errors="strict")
        while True:
            line = stream.readline(maximum_line + 1)
            if not line:
                break
            require(len(line) <= maximum_line, "Audit line exceeds review memory bound")
            if MARKER not in line:
                continue
            tail = line.split(MARKER, 1)[1]
            kind, body = tail.split(" ", 1)
            row = json.loads(body.strip())
            if kind in {"PUBLIC", "CONTRACT", "DEPENDENCY_FIELD"}:
                field = "body" if kind == "CONTRACT" else "type"
                rendered = row.pop(field)
                require(isinstance(rendered, str) and rendered and "⋯" not in rendered,
                        "Empty/truncated actual audit rendering")
                row[field + "_sha256"] = digest_bytes(rendered.encode())
                row[field + "_characters"] = len(rendered)
                del rendered
            if kind == "PUBLIC":
                name = row["name"]
                require(name in required and name not in public, "Unexpected/duplicate public head")
                require(all(row[k] == required[name][k] for k in ("module", "kind")),
                        "Actual public owner/kind mismatch")
                public[name] = row
            elif kind == "CONTRACT":
                name = row["name"]
                require(name in expected["contract_names"] and name not in contracts,
                        "Unexpected/duplicate contract definition")
                require(row["module"] == required[name]["module"], "Contract owner mismatch")
                contracts[name] = row
            elif kind == "DEPENDENCY_FIELD":
                name = row["name"]
                require(name in expected["dependency_fields"] and name not in fields,
                        "Unexpected/duplicate dependency field")
                owner = ("JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces"
                         if ".RecoveredMap." in name else "JainFirst.Floer.ContinuationCore")
                require(row["module"] == owner and row["kind"] == DEPENDENCY_FIELD_KINDS[name],
                        "Dependency field owner/exact imported-view kind mismatch")
                fields[name] = row
            elif kind == "AXIOMS":
                name = row["name"]
                require(name not in axioms and row["module"] in IMPLEMENTATIONS,
                        "Duplicate/unowned actual-origin declaration")
                require(row["kind"] != "axiom", "New owned axiom is prohibited")
                require(len(row["axioms"]) == len(set(row["axioms"]))
                        and set(row["axioms"]) <= STD3, "Unexpected recursive axiom")
                require(row["required_public"] == (name in required), "Required-public marker mismatch")
                for flag in ("private", "exported", "required_public"):
                    require(type(row[flag]) is bool, "Invalid origin boolean")
                axioms[name] = row
            elif kind == "ORIGIN":
                owner = row["module"]
                require(owner in IMPLEMENTATIONS and owner not in origins,
                        "Duplicate/unowned origin summary")
                origins[owner] = row
            elif kind == "TOTAL":
                totals.append(row)
            else:
                raise ReviewError("Unexpected audit marker: " + kind)
    require(set(public) == set(required), "Actual public audit coverage incomplete")
    require(set(contracts) == expected["contract_names"], "Actual contract body coverage incomplete")
    require(set(fields) == expected["dependency_fields"], "Actual dependency field coverage incomplete")
    require(set(origins) == set(IMPLEMENTATIONS) and len(totals) == 1, "Origin/total coverage incomplete")
    for name, row in public.items():
        require(name in axioms, "Public head missing from actual-origin enumeration")
        actual = axioms[name]
        require(actual["exported"] and not actual["private"] and actual["required_public"],
                "Required head is not public/exported")
        require(all(actual[k] == row[k] for k in ("module", "kind", "type_fingerprint")),
                "Public and actual-origin rows disagree")
    all_axioms = set()
    for owner, origin in origins.items():
        rows = [r for r in axioms.values() if r["module"] == owner]
        heads = [r for r in required.values() if r["module"] == owner]
        union = set().union(*(set(r["axioms"]) for r in rows))
        all_axioms |= union
        checks = {
            "declarations": len(rows), "private": sum(r["private"] for r in rows),
            "exported": sum(r["exported"] for r in rows), "required_public": len(heads),
            "required_theorems": sum(r["kind"] == "theorem" for r in heads),
            "required_definitions": sum(r["kind"] == "definition" for r in heads),
            "required_inductives": 0,
        }
        require(rows and all(origin[k] == v for k, v in checks.items()), "Origin counts disagree")
        require(set(origin["distinct_axioms"]) == union, "Origin axiom union disagrees")
    total = totals[0]
    checks = {
        "modules": 12, "declarations": len(axioms),
        "private": sum(r["private"] for r in axioms.values()),
        "exported": sum(r["exported"] for r in axioms.values()),
        "required_public": 44, "contract_definitions": 10, "dependency_contract_fields": 12,
        "required_theorems": 34, "required_definitions": 10, "required_inductives": 0,
    }
    require(all(total[k] == v for k, v in checks.items()), "Audit total counts disagree")
    require(set(total["allowed_axioms"]) == STD3 and set(total["distinct_axioms"]) == all_axioms,
            "Audit total axiom set disagrees")
    return {
        "status": "actual-emitted-audit-integrity-passed", "log_sha256": archive.sha(path),
        "totals": total, "origins": origins, "public_views": public,
        "contract_views": contracts, "dependency_field_views": fields,
        "actual_origin_count": len(axioms),
        "actual_origin_rows_commitment_sha256": digest_bytes(json.dumps(axioms, sort_keys=True).encode()),
        "limitation": "Rendered content hashes certify complete coverage; a human original-contract review of the actual rendered types/bodies is still required.",
    }


def verify_run(archive, prefix, expected):
    plan = archive.json(prefix + "/plan.json")
    verify_plan(plan, expected)
    summary = archive.json(prefix + "/summary.json")
    require(summary["plan"] == plan, "Summary/plan mismatch")
    identity = summary["identity"]
    require(identity["compiler_sha256"] == COMPILER and identity["platform"] == "Linux"
            and identity["architecture"] == "x86_64", "Compiler/platform identity mismatch")
    require(identity["configuration"] == expected["configuration_sha256"], "Build configuration changed")
    result = {"run_path": prefix, "status": summary["status"], "exit_code": summary.get("exit_code"),
              "summary_sha256": archive.sha(prefix + "/summary.json"), "passed": [],
              "failed": [], "blocked": [], "pending": list(OWNED), "audit": None,
              "incremental_diagnostics": incremental_diagnostics(archive, prefix),
              "imports": {"fresh_owned_output": 0, "borrowed_project_inventory": 0,
                          "external_runtime_checked": 0, "lake_metadata_runtime_checked": 0}}
    receipt_path = prefix + "/strict-results.json"
    if receipt_path not in archive.files:
        result["status"] = "no-fresh-receipt-incremental-or-infrastructure-failure"
        result["not_freshly_executed"] = list(OWNED)
        return result
    receipt = archive.json(receipt_path)
    require(receipt["audits"] == [AUDIT], "Receipt audit scope mismatch")
    inherited_path = prefix + "/strict-inherited.json"
    require(inherited_path in archive.files, "Fresh receipt lacks inherited inventory")
    inherited = archive.json(inherited_path)
    require(inherited["owned_roots"] == OWNED, "Inherited namespace owned scope mismatch")
    borrowed = inherited["borrowed"]
    for path, rec in borrowed.items():
        require(bool(SHA.fullmatch(rec["sha256"])) and "/strict/" in path,
                "Invalid inherited inventory entry")
        relative = path.split("/strict/", 1)[1]
        require(not any(relative.startswith(module.replace(".", "/") + ".") for module in OWNED),
                "Fresh owned root was improperly inherited")
    records = receipt["records"]
    names = [r["module"] for r in records]
    require(len(names) == len(set(names)) and set(names) <= set(OWNED), "Receipt root ownership mismatch")
    owned_output_hashes = {}
    for row in records:
        if row.get("status") in {"passed", "failed"}:
            for path, value in row.get("outputs_sha256", {}).items():
                require(safe_relative(path), "Unsafe output receipt path")
                require(prefix + "/" + path in archive.files, "Passed output facet omitted")
                require(archive.sha(prefix + "/" + path) == value, "Owned output bytes mismatch")
                if row["status"] == "passed":
                    owned_output_hashes[path] = value
    for row in records:
        module = row["module"]
        result["pending"].remove(module)
        if row["status"] == "blocked-by-failed-owned-import":
            result["blocked"].append(module)
            continue
        require(row["source_sha256"] == expected["source_sha256"][module],
                "Receipt source mismatch: " + module)
        require(row["compiler_sha256"] == COMPILER, "Receipt compiler mismatch")
        log_path = prefix + "/logs/" + module + ".log"
        require(archive.sha(log_path) == row["log_sha256"], "Receipt log bytes mismatch")
        command = row["compiler_command"]
        require(len(command) == 9 and command[1:3] == ["-DwarningAsError=true", "-j1"]
                and re.fullmatch(r"-M[1-9][0-9]*", command[3])
                and command[4] == "-o" and command[6] == "-i"
                and command[8].endswith("/" + module_path(module)), "Unexpected strict compiler command")
        require(row["command"][1:] == command[1:], "Gate changed compiler arguments")
        stem = module.replace(".", "/")
        require(command[5].endswith("/strict/" + stem + ".olean")
                and command[7].endswith("/strict/" + stem + ".ilean"), "Strict output paths mismatch")
        for path, value in row["imports_sha256"].items():
            require(bool(SHA.fullmatch(value)), "Invalid imported payload digest")
            if "/strict/" in path:
                rel = "strict/" + path.split("/strict/", 1)[1]
                if rel in owned_output_hashes:
                    require(owned_output_hashes[rel] == value, "Imported fresh owned payload differs")
                    result["imports"]["fresh_owned_output"] += 1
                else:
                    require(path in borrowed and borrowed[path]["sha256"] == value,
                            "Imported project payload is neither owned nor in inherited inventory")
                    result["imports"]["borrowed_project_inventory"] += 1
            else:
                require("/.lake/packages/" in path or "/lib/lean/" in path,
                        "Unclassified imported payload path")
                key = "lake_metadata_runtime_checked" if path.endswith((".hash", ".trace")) else "external_runtime_checked"
                result["imports"][key] += 1
        if row["status"] == "passed":
            require(row["exit_code"] == 0 and row["inputs_stable"] is True,
                    "Passed receipt lacks stable successful inputs")
            expected_outputs = {"strict/" + stem + suffix for suffix in FACETS}
            require(set(row["outputs_sha256"]) == expected_outputs, "Fresh root needs all six facets")
            result["passed"].append(module)
        else:
            require(row["status"] == "failed", "Unknown strict receipt status")
            result["failed"].append({"module": module, "exit_code": row["exit_code"],
                                     "inputs_stable": row.get("inputs_stable"),
                                     "log": log_path, "log_sha256": row["log_sha256"]})
    result["strict_results_sha256"] = archive.sha(receipt_path)
    result["inherited_inventory_sha256"] = archive.sha(inherited_path)
    result["inherited_inputs_stable"] = inherited.get("inputs_stable")
    result["not_freshly_executed"] = sorted(result["pending"] + result["blocked"])
    if AUDIT in result["passed"]:
        result["audit"] = audit_output(archive, prefix + "/logs/" + AUDIT + ".log", expected)
    if set(result["passed"]) == set(OWNED):
        require(inherited["inputs_stable"] is True and summary["exit_code"] == 0
                and summary["status"] == "strict-roots-passed-review-required",
                "All-root receipt lacks complete stable fresh-run summary")
        result["status"] = "all-13-fresh-roots-and-emitted-audit-integrity-passed"
    return result


def review_artifact(args, git, expected):
    archive = EvidenceArchive(args.artifact, args.sha256)
    require(args.producer_metadata is not None, "Authentic producer API snapshot is required")
    producer = json.loads(args.producer_metadata.read_text())
    require(producer["id"] == args.run_id and producer["run_attempt"] == args.attempt,
            "Authentic producer run/attempt mismatch")
    require(producer["head_sha"] == args.controller and producer["event"] == "push"
            and producer["path"] == WORKFLOW
            and producer["head_branch"] == "codex/continuation-physical-jets-check-a822",
            "Authentic producer controller/workflow mismatch")
    require(producer["repository"]["full_name"] == "gexahedron/unit-vector-flows-lean"
            and producer["head_repository"]["full_name"] == "gexahedron/unit-vector-flows-lean",
            "Authentic producer repository mismatch")
    require(args.job_metadata is not None, "Authentic job API snapshot is required")
    job = json.loads(args.job_metadata.read_text())
    require(job["id"] == JOB_ID and job["run_id"] == RUN_ID
            and job["run_attempt"] == args.attempt and job["head_sha"] == CONTROLLER
            and job["head_branch"] == producer["head_branch"]
            and job["name"] == "scoped-verification",
            "Authentic producer job identity mismatch")
    require(args.artifact_metadata is not None, "Authentic artifact API snapshot is required")
    artifact_metadata = json.loads(args.artifact_metadata.read_text())
    require(artifact_metadata["name"] == f"continuation-physical-jets-application-a822-{args.run_id}-{args.attempt}"
            and artifact_metadata["digest"] == "sha256:" + args.sha256
            and artifact_metadata["size_in_bytes"] == args.artifact.stat().st_size,
            "Authentic artifact identity/size/digest mismatch")
    association = artifact_metadata["workflow_run"]
    require(association["id"] == args.run_id and association["head_sha"] == args.controller
            and association["head_branch"] == producer["head_branch"],
            "Artifact does not belong to the authentic producer")
    source = archive.json("verification-provenance/source.json")
    require(source["proof_commit"] == PROOF and source["proof_tree"] == expected["proof_tree"],
            "Producer source revision mismatch")
    require(source["controller_commit"] == args.controller and source["workflow_commit"] == args.controller,
            "Producer controller mismatch")
    require(str(source["producer_run_id"]) == str(args.run_id)
            and str(source["producer_attempt"]) == str(args.attempt), "Producer run/attempt mismatch")
    require(source["implementation_roots"] == IMPLEMENTATIONS and source["audit_roots"] == [AUDIT]
            and source["owned_roots"] == OWNED and source["action"] == ACTION,
            "Producer explicit ownership mismatch")
    before, after = source["source_sha256_before"], source.get("source_sha256_after")
    require(source.get("inputs_unchanged") is True and before == after, "Producer source inputs changed")
    require(set(before) == expected["tracked_paths"], "Producer tracked-source inventory differs from Git tree")
    require(all(bool(SHA.fullmatch(value)) for value in before.values()), "Invalid producer source hash")
    require(before[CORE_CONTRIBUTION] == git.sha(PROOF, CORE_CONTRIBUTION),
            "Old-core manifest source binding differs")
    for module, value in expected["source_sha256"].items():
        require(before.get(module_path(module)) == value, "Current proof closure differs from producer: " + module)
    for path in [CONTRIBUTION, *CONFIGS, *HELPERS, *(module_path(m) for m in OWNED)]:
        bound = "verification-provenance/bound-sources/" + path
        value = git.sha(PROOF, path)
        require(before[path] == value and archive.sha(bound) == value, "Bound source bytes mismatch: " + path)
    core = source["unchanged_core_dependency"]
    require(core["commit"] == CORE and core["source_sha256"] == expected["core_source_sha256"],
            "Unchanged old-core dependency binding differs")
    for path, value in core["source_sha256"].items():
        require(before[path] == value, "Producer changed old core")
    tools = archive.json("verification-provenance/toolchain-and-packages.json")
    require(tools["compiler_sha256"] == COMPILER, "Producer compiler differs")
    lock = json.loads(git.read(PROOF, "lake-manifest.json"))
    require(set(tools["packages"]) == {p["name"] for p in lock["packages"]}, "Package inventory mismatch")
    for package in lock["packages"]:
        rec = tools["packages"][package["name"]]
        require(rec["source_revision"] == package["rev"] and rec["url"] == package["url"],
                "Locked package revision mismatch")
    verify_plan(archive.json("plan.json"), expected)
    run_paths = sorted({name.rsplit("/", 1)[0] for name in archive.files
                        if re.fullmatch(r"runs/[0-9]+/plan.json", name)})
    reviews = [verify_run(archive, prefix, expected) for prefix in run_paths]
    complete = [r for r in reviews if r["status"] == "all-13-fresh-roots-and-emitted-audit-integrity-passed"]
    passed = sorted(set().union(*(set(r["passed"]) for r in reviews))) if reviews else []
    incremental_outputs = {}
    for name in archive.files:
        if name.startswith(("partial-incremental-facets/", "partial-incremental-ir/")):
            relative = name.split("/", 1)[1]
            matches = [module for module in OWNED if relative.startswith(module.replace(".", "/") + ".")]
            require(len(matches) == 1, "Unowned partial incremental output")
            incremental_outputs.setdefault(matches[0], {})[name] = archive.sha(name)
    return {
        "schema": "jain-a822-hosted-receipt-output-review-v1",
        "status": "compiler-evidence-integrity-passed" if complete else "incomplete-hosted-evidence",
        "acceptance": "No automatic mathematical or blueprint acceptance; independent original-contract review of actual output remains necessary.",
        "artifact_sha256": archive.sha256, "artifact_files": len(archive.files),
        "artifact_id": artifact_metadata["id"],
        "artifact_api_snapshot_sha256": digest_bytes(args.artifact_metadata.read_bytes()),
        "producer_api_snapshot_sha256": digest_bytes(args.producer_metadata.read_bytes()),
        "producer_job_id": JOB_ID,
        "job_api_snapshot_sha256": digest_bytes(args.job_metadata.read_bytes()),
        "proof_commit": PROOF, "controller_commit": args.controller,
        "producer_run_id": args.run_id, "producer_attempt": args.attempt,
        "project_source_count": expected["project_source_count"],
        "project_source_closure_commitment_sha256": expected["source_closure_commitment_sha256"],
        "owned_roots": OWNED, "passed_at_least_once": passed,
        "pending_roots": sorted(set(OWNED) - set(passed)), "runs": reviews,
        "partial_incremental_outputs": incremental_outputs,
        "partial_incremental_acceptance": "None. Existing incremental facets are preserved progress and do not replace fresh owned-root checks.",
        "source_binding_sha256": archive.sha("verification-provenance/source.json"),
        "file_inventory_sha256": archive.sha("file-inventory.json"),
        "input_stability_scope": "All project source bytes are bound to immutable Git blobs. Every fresh record binds its complete direct import inventory and all output facets; project imports agree with fresh outputs or the complete stable inherited inventory. External payload stability is the unchanged checker runtime assertion, with locked package/compiler identity. Dependency bytes not included in this proof artifact are not claimed to have been independently rehashed here.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/home/agent/jain-a822/repo"))
    parser.add_argument("--artifact", type=Path)
    parser.add_argument("--sha256")
    parser.add_argument("--producer-metadata", type=Path)
    parser.add_argument("--artifact-metadata", type=Path)
    parser.add_argument("--job-metadata", type=Path)
    parser.add_argument("--run-id", type=int, default=RUN_ID)
    parser.add_argument("--attempt", type=int, default=1)
    parser.add_argument("--controller", default=CONTROLLER)
    parser.add_argument("--source-only", action="store_true")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    require(bool(re.fullmatch(r"[0-9a-f]{40}", args.controller)), "Invalid controller commit")
    require(args.controller == CONTROLLER and args.run_id == RUN_ID and args.attempt == 1,
            "Frozen v4 review requires its exact controller, run, and attempt")
    git = GitSources(args.repo)
    try:
        expected = source_expectations(git)
        if args.source_only:
            report = {
                "schema": "jain-a822-hosted-review-helper-preparation-v1",
                "status": "source-and-expectations-prepared-only-no-hosted-result-reviewed",
                "proof_commit": PROOF, "proof_tree": expected["proof_tree"],
                "controller_commit": args.controller, "controller_workflow_blob": WORKFLOW_BLOB,
                "expected_producer_run_id": RUN_ID, "expected_producer_attempt": 1,
                "expected_producer_job_id": JOB_ID,
                "owned_roots": OWNED, "project_source_count": expected["project_source_count"],
                "source_closure_commitment_sha256": expected["source_closure_commitment_sha256"],
                "required_public_heads": len(expected["required_public"]),
                "contract_definitions": len(expected["contract_names"]),
                "dependency_fields": len(expected["dependency_fields"]),
                "common_helpers_sha256": HELPERS, "compiler_sha256": COMPILER,
                "manifest_sha256": expected["manifest_sha256"],
                "audit_source_sha256": expected["audit_source_sha256"],
            }
        else:
            require(args.artifact is not None and args.sha256 is not None,
                    "Review requires artifact path and independently obtained ZIP digest")
            report = review_artifact(args, git, expected)
    except Exception as error:
        report = {"schema": "jain-a822-hosted-receipt-output-review-v1",
                  "status": "review-rejected-or-incomplete", "acceptance": "none",
                  "error_class": type(error).__name__, "error": str(error)}
    finally:
        git.close()
    report["review_helper_sha256"] = digest_bytes(Path(__file__).read_bytes())
    report["reviewer_revision"] = "v4-exact-e5c73b8-48356443837-projection-view-correction"
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: report[k] for k in ("status", "proof_commit", "error", "pending_roots")
                      if k in report}, indent=2))
    return 0 if report["status"] in {
        "source-and-expectations-prepared-only-no-hosted-result-reviewed",
        "compiler-evidence-integrity-passed"} else 2


if __name__ == "__main__":
    raise SystemExit(main())
