"""Exact historical recipe classification; never artifact or proof acceptance.

Proposed integration (not installed by importing this file): after initializing
the unchanged original receipt library, construct HistoricalRecipeAuthority
with the source-controlled table hash and current immutable proof pin, then
explicitly bind legacy.receipt_memory_mib to authority.receipt_memory_mib.

This replaces only resource-recipe resolution. The original recursive policy,
source-certificate algorithm, full-command equality, snapshots, six-part output
and log checks remain in their original callers. No legacy global resource sets
are enlarged, no receipt is rewritten, and no historical producer is executed.
"""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path, PurePosixPath


SCHEMA = "f409-authenticated-historical-recipes/v1"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def strict_json(data):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, "Duplicate historical recipe/receipt JSON key")
            value[key] = item
        return value

    def invalid(_):
        raise ValueError("Non-finite historical recipe/receipt JSON number")

    return json.loads(data, object_pairs_hook=unique, parse_constant=invalid)


def validate_public_bundle(table_path, table):
    """Check bounded source snapshots in one flat control; never extract them."""
    path = table_path.with_name("historical-public-sources.json")
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= 1024 * 1024,
            "Historical public-source bundle is absent, linked, or oversized")
    bundle = strict_json(path.read_bytes())
    require(bundle["schema"] == "f409-historical-public-source-bundle/v1"
            and isinstance(bundle["manifest_utf8"], str), "Historical bundle schema differs")
    manifest_bytes = bundle["manifest_utf8"].encode()
    require(sha256(manifest_bytes) == bundle["manifest_sha256"] == table["public_snapshots_sha256"],
            "Historical public-source manifest differs")
    manifest = strict_json(manifest_bytes)
    require(manifest["schema"] == "f409-historical-recipe-public-snapshots/v1"
            and manifest["repository"] == table["repository"], "Historical source manifest scope differs")
    files = {row["path"]: row for row in manifest["files"]}
    require(len(files) == len(manifest["files"]) == len(bundle["files"]) == 23
            and set(files) == set(bundle["files"]), "Historical source bundle inventory differs")
    for name, row in files.items():
        logical = PurePosixPath(name)
        require(str(logical) == name and not logical.is_absolute() and ".." not in logical.parts
                and name.startswith("public/") and isinstance(bundle["files"][name], str),
                "Historical source logical name/content is malformed")
        data = bundle["files"][name].encode()
        require(len(data) == row["bytes"] and sha256(data) == row["sha256"],
                "Historical public-source bytes differ")
        if row["git_blob"] is not None:
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            require(blob == row["git_blob"], "Historical public-source Git blob differs")
    referenced = [row for producer in table["producers"].values() for row in producer["public_sources"].values()]
    referenced += [entry["public_source_snapshot"] for entry in table["entries"].values()]
    require(len(referenced) == len(files) and {row["path"] for row in referenced} == set(files),
            "Historical table does not bind the entire public bundle")
    for row in referenced:
        require(all(files[row["path"]][key] == row[key] for key in ("path", "bytes", "sha256", "git_blob")),
                "Historical table/public snapshot binding differs")
    return sha256(path.read_bytes())


class HistoricalRecipeAuthority:
    """Recognize exactly five authenticated historical receipt byte strings.

    Unknown receipt bytes receive the unchanged original resolver. This class
    never turns an unknown 10000 MiB command into an accepted recipe. A matched
    receipt receives the exact historically documented budget, after redundant
    module, producer, command and own-source binding. Its physical/source replay
    qualification must still be performed by the original caller.
    """

    def __init__(self, legacy, table_path, *, expected_sha256, expected_current_proof):
        require(isinstance(expected_sha256, str) and re.fullmatch(r"[0-9a-f]{64}", expected_sha256),
                "Historical table needs an externally pinned SHA256")
        require(isinstance(expected_current_proof, str) and re.fullmatch(r"[0-9a-f]{40}", expected_current_proof),
                "Historical table needs an immutable current proof pin")
        path = Path(table_path)
        require(path.is_file() and not path.is_symlink(), "Historical table must be a physical control file")
        raw = path.read_bytes()
        require(sha256(raw) == expected_sha256, "Historical table differs from reviewed control pin")
        table = strict_json(raw)
        require(table["schema"] == SCHEMA and table["repository"] == "gexahedron/unit-vector-flows-lean"
                and table["current_proof"] == expected_current_proof,
                "Historical table is outside its reviewed repository/proof scope")
        require(isinstance(table["entries"], dict) and len(table["entries"]) == 5
                and set(table["producers"]) == {"native-local-fullness", "coherent-broken-collar"},
                "Unexpected historical recipe inventory")
        require(not isinstance(getattr(legacy.receipt_memory_mib, "__self__", None), HistoricalRecipeAuthority),
                "Historical resource authority is already installed")
        self.public_bundle_sha256 = validate_public_bundle(path, table)
        self.legacy = legacy
        self.original_receipt_memory_mib = legacy.receipt_memory_mib
        self.table = table
        self.table_sha256 = expected_sha256
        self.observations = {}

    def classification(self, module, node, receipt):
        """Return a digest-bound recipe record, or None for the original route."""
        entry = self.table["entries"].get(module)
        if entry is None:
            return None
        path = self.legacy.RECEIPTS / (module + ".json")
        require(path.is_file() and not path.is_symlink(), "Historical receipt must be a physical original file")
        raw = path.read_bytes()
        if sha256(raw) != entry["receipt_sha256"]:
            return None
        q = strict_json(raw)
        require(q == receipt, "Historical budget requested for different in-memory receipt")
        producer = self.table["producers"][entry["producer"]]
        require(q["module"] == module and node["root"] == self.legacy.REPO
                and q["cwd"] == entry["cwd"] == str(self.legacy.REPO),
                "Historical module/root/cwd binding differs")
        require(entry["role"] in {"owned-strict", "explicit-inherited-resource"}
                and type(entry["memory_mib"]) is int and entry["memory_mib"] == 10000
                and isinstance(entry["warningAsError"], bool)
                and entry["warningAsError"] == (entry["role"] == "owned-strict"),
                "Historical role/resource binding differs")
        require(q.get("verificationKind") is None and "memoryRetry" not in q
                and type(q["exit_code"]) is int and q["exit_code"] == 0
                and q["stable"] is True and q["warningAsError"] is entry["warningAsError"],
                "Historical recipe is not its direct successful invocation")
        require(q["ciExecution"] == entry["ci_execution"], "Historical invocation identity/times differ")
        ci = q["ciExecution"]
        require(ci["GITHUB_RUN_ID"] == producer["run_id"]
                and ci["GITHUB_RUN_ATTEMPT"] == producer["run_attempt"]
                and ci["GITHUB_SHA"] == ci["CONSERVATION_CI_WORKFLOW_SHA"] == producer["executed_workflow_commit"],
                "Historical producer/workflow binding differs")
        require(q["compilerDistribution"] == {"release": "v4.36.0", "lean_binary_sha256": producer["compiler_sha256"]}
                and producer["compiler_sha256"] == self.legacy.COMPILER_SHA,
                "Historical compiler binding differs")
        source = str(self.legacy.REPO / entry["source_path"])
        require(str(node["source"]) == source and q["source_and_imports_before"] == q["source_and_imports_after"]
                and q["source_and_imports_after"][source] == entry["source_sha256"],
                "Historical own-source binding differs")
        require(q["packageOptions"] == self.legacy.package_options(module, node)
                and q["packageConfiguration"] == self.legacy.package_configuration(node),
                "Historical package recipe/configuration differs")
        expected = self.legacy.compiler_command(module, node, entry["warningAsError"], entry["memory_mib"])
        require(q["command"] == entry["command"] == expected, "Historical full command differs")
        replay = q["sourceReplay"]
        require(replay["kind"] == "fresh-compiler" and replay["strictInvocation"] is entry["warningAsError"]
                and replay["before"] == replay["after"] == entry["recorded_source_certificate"],
                "Historical recorded recursive certificate differs")
        result = {
            "table_sha256": self.table_sha256, "module": module,
            "receipt_sha256": entry["receipt_sha256"], "producer": entry["producer"],
            "role": entry["role"], "memory_mib": entry["memory_mib"],
            "scope": "Recipe classification only; all original currentness checks remain required.",
        }
        self.observations[module] = result
        return result

    def receipt_memory_mib(self, module, node, receipt):
        classified = self.classification(module, node, receipt)
        if classified is not None:
            return classified["memory_mib"]
        return self.original_receipt_memory_mib(module, node, receipt)

    def report(self):
        """Optional separate evidence record; existing namespace rows stay intact."""
        return {"schema": "f409-historical-recipe-classifications/v1",
                "table_sha256": self.table_sha256,
                "public_bundle_sha256": self.public_bundle_sha256,
                "current_proof": self.table["current_proof"],
                "classifications": [self.observations[m] for m in sorted(self.observations)],
                "scope": "Recipe classification only; no physical or mathematical acceptance."}
