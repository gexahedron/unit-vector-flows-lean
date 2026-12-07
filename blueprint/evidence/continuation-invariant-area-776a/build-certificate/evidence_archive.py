#!/usr/bin/env python3
"""Preserve the accepted nine-run invariant-area evidence without altering bytes.

The plan/pack commands require both the independent executable review and the
separate final mathematical verdict. They do not run Lean or promote the broad
class-identification action. The verify command is portable storage verification,
not another mathematical acceptance decision. Expiring download responses and
authentication environment variables are never part of the selected inventory.
"""

import argparse
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tarfile
import tempfile


SCHEMA = "continuation-invariant-area-byte-evidence/v1"
PLAN_SCHEMA = "continuation-invariant-area-publication-plan/v1"
MATH_SCHEMA = "continuation-invariant-area-mathematical-acceptance/v1"
ACTION = "cylindrical-continuation-energy--class-identification"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
PREFIX = "JainFirst.Pairwise.NativeContinuationEndpointInvariantArea"
IMPLEMENTATIONS = {PREFIX + x for x in ("Sides", "", "Branes", "Application")}
PREREQUISITES = {
    "JainFirst.Unconditional.Extraction.EnergyArea.LabelCharts",
    "JainFirst.Unconditional.CrossBlock.Energy.FamilyCaps",
    "JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPairArea",
}
AUDIT = PREFIX + "Audit"
CONSUMER = "ContinuationInvariantAreaConsumer"
REQUIRED = IMPLEMENTATIONS | PREREQUISITES | {AUDIT, CONSUMER}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONSUMER_THEOREMS = {
    "JainFirst.Pairwise.NativeContinuationInvariantAreaReferee.exists_diagonal_cut",
    "JainFirst.Pairwise.NativeContinuationInvariantAreaReferee.selectedRelative_diagonal_invariantArea_cuts",
}
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
EVIDENCE = "blueprint/evidence/continuation-invariant-area-776a"
CONTRIBUTION = "ci/lean/contributions/continuation-invariant-area-20261207-776a.json"
MANUSCRIPT = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
MAX_TOTAL = 1024 * 1024 * 1024
MAX_FILES = 40000
PART_BYTES = 256 * 1024
REQUIRED_ROLES = {
    "legacy-effective-closure-verification", "legacy-dependency-verification",
    "legacy-dependency-closure", "recovered-effective-closure",
    "authenticated-inputs", "environment", "reviewed-source-binding",
}
ENVIRONMENT_KEYS = {
    "PATH", "LEAN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT",
    "LEAN_NUM_THREADS", "JAIN_REAL_LEAN", "JAIN_RUN_TAG",
    "JAIN_MIN_AVAILABLE_MIB", "JAIN_LEAN_CACHE", "JAIN_LEAN_JOBS",
    "JAIN_LEAN_MEMORY_MIB", "JAIN_LEAN_SLOTS", "LAKE_OVERRIDE_LEAN",
    "LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS", "LAKE_CACHE_DIR",
}
SENSITIVE_PATTERNS = [
    re.compile(rb"\bgh[pousr]_[A-Za-z0-9]{20,}\b"),
    re.compile(rb"\bgithub_pat_[A-Za-z0-9_]{20,}\b"),
    re.compile(rb"\bAKIA[0-9A-Z]{16}\b"),
    re.compile(rb"-----BEGIN (?:[A-Z]+ )*PRIVATE KEY-----"),
    re.compile(rb"(?i)\bauthorization[\"' :\t]+(?:bearer|basic)[ \t]+[A-Za-z0-9+/_.=-]{20,}"),
    re.compile(rb"(?i)https?://[^\s\"'<>]{0,8000}[?&](?:sig|x-amz-signature|x-goog-signature|access_token|auth_token)=[^&\s\"'<>]+"),
    re.compile(rb"(?i)https?://[^/\s\"'<>:]+:[^/@\s\"'<>]+@"),
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    return json.loads(
        Path(path).read_bytes(), object_pairs_hook=pairs,
        parse_constant=lambda value: (_ for _ in ()).throw(
            ValueError("Nonfinite JSON value: " + value)),
    )


def pretty(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()


def identity(path):
    path = Path(path)
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    return {"bytes": path.stat().st_size, "sha256": digest}


def safe_name(name):
    require(isinstance(name, str) and name and len(name) <= 1024,
            "Invalid archive name")
    require("\\" not in name and "\0" not in name, "Unsafe archive name")
    path = PurePosixPath(name)
    require(path.parts and not path.is_absolute() and ".." not in path.parts
            and "." not in path.parts and str(path) == name,
            "Noncanonical archive name: " + name)
    return name


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def public_text_scan(path, role):
    """Reject selected credential material; never rewrite a selected file."""
    path = Path(path)
    if path.suffix not in {".json", ".log", ".py", ".lean", ".md", ".toml", ".txt"} \
            and path.name != "lean-toolchain":
        return False
    tail = b""
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            window = tail + chunk
            require(not any(pattern.search(window) for pattern in SENSITIVE_PATTERNS),
                    "Credential or signed download URL in selected text: " + str(path))
            tail = window[-16384:]
    if role == "environment":
        environment = read_json(path).get("environment")
        require(isinstance(environment, dict), "Missing curated environment")
        require(set(environment).issubset(ENVIRONMENT_KEYS),
                "Unapproved environment keys: " + ", ".join(sorted(set(environment) - ENVIRONMENT_KEYS)))
        require(all(isinstance(value, str) for value in environment.values()),
                "Environment values must be explicit strings")
    return True


def collect(args):
    repo, state = args.repo.resolve(), args.state.resolve()
    review_path, math_path = args.review.resolve(), args.mathematical_review.resolve()
    checker = repo / EVIDENCE / "referee/check_evidence.py"
    require(re.fullmatch(r"[0-9a-f]{40}", args.source_commit) is not None,
            "Use the full frozen proof-source commit")
    commit = git(repo, "rev-parse", "--verify", args.source_commit + "^{commit}").decode().strip()
    require(commit == args.source_commit, "Source commit did not resolve exactly")
    review, verdict = read_json(review_path), read_json(math_path)
    require(review.get("status") == "passed", "Independent executable review has not passed")
    require(verdict.get("schema") == MATH_SCHEMA and verdict.get("status") == "accepted",
            "Independent final mathematical verdict is absent")
    require(verdict.get("proof_source_commit") == commit, "Mathematical verdict source mismatch")
    require(verdict.get("executable_review_sha256") == identity(review_path)["sha256"],
            "Mathematical verdict is not bound to this executable review")
    require(verdict.get("original_action") == ACTION
            and verdict.get("original_action_status_retained") == "Open",
            "The broader class-identification action must remain Open")
    require(isinstance(verdict.get("accepted_scope"), str) and verdict["accepted_scope"].strip()
            and isinstance(verdict.get("not_established"), list) and verdict["not_established"],
            "The finite mathematical scope and remaining obligations must be explicit")
    require(review.get("compiler_sha256") == COMPILER
            and review.get("checker_sha256") == identity(checker)["sha256"],
            "Review/compiler/checker identity mismatch")
    require(set(review.get("runs", {})) == REQUIRED, "Exactly nine fresh reviewed modules are required")
    require(review.get("original_action") == ACTION
            and review.get("original_action_status_retained") == "Open",
            "Executable review changed the action scope")
    total = review.get("audit_totals", {})
    require(total.get("modules") == 4 and total.get("required_public") == 16
            and total.get("required_theorems") == 11 and total.get("required_definitions") == 5
            and total.get("declarations", 0) >= 16
            and set(total.get("allowed_axioms", [])) == ALLOWED_AXIOMS,
            "Exhaustive audit totals are incomplete")
    require(set(review.get("consumer_axioms", {})) == CONSUMER_THEOREMS
            and all(set(value).issubset(ALLOWED_AXIOMS)
                    for value in review["consumer_axioms"].values()),
            "Independent consumer transcript is incomplete")

    files, sources, fresh_roots = {}, {}, {}
    scanned = 0

    def add(name, path, expected=None, role="evidence"):
        nonlocal scanned
        name = safe_name(name)
        supplied = Path(path)
        actual = supplied.resolve(strict=True)
        require(actual.is_file(), "Selected input is not a regular file: " + str(supplied))
        meta = identity(actual)
        require(expected is None or meta["sha256"] == expected,
                "Selected input digest changed: " + str(supplied))
        if name in files:
            require(files[name]["sha256"] == meta["sha256"],
                    "Conflicting archive name: " + name)
            return
        scanned += public_text_scan(actual, role)
        files[name] = dict(meta, path=str(actual), supplied_path=str(supplied), role=role)

    def source(name, path, expected=None):
        path = Path(path).resolve(strict=True)
        relative = path.relative_to(repo).as_posix()
        meta = identity(path)
        require(expected is None or meta["sha256"] == expected, "Source changed after review: " + relative)
        committed = git(repo, "show", commit + ":" + relative)
        require(hashlib.sha256(committed).hexdigest() == meta["sha256"],
                "Source differs from frozen Git object: " + relative)
        sources[relative] = meta["sha256"]
        add(name, path, meta["sha256"], "proof-source")

    support = review.get("publication_support_files")
    require(isinstance(support, dict) and support, "Missing explicit reviewed support-file inventory")
    roles = set()
    for name, item in sorted(support.items()):
        require(isinstance(item, dict) and {"path", "sha256", "role"}.issubset(item),
                "Incomplete support-file record: " + name)
        roles.add(item["role"])
        add(name, item["path"], item["sha256"], item["role"])
    require(REQUIRED_ROLES.issubset(roles),
            "Required provenance roles absent: " + ", ".join(sorted(REQUIRED_ROLES - roles)))

    inherited_path = state / "recovered-inherited-receipts.json"
    inherited = read_json(inherited_path)
    require(inherited.get("status") == "passed" and inherited.get("errors") == []
            and inherited.get("modules_checked") == 2895
            and inherited.get("strict_inherited_modules") == 38
            and inherited.get("ordinary_inherited_modules") == 2857,
            "Inherited ordinary/strict receipt inventory is incomplete")
    require(identity(inherited_path)["sha256"] in {item["sha256"] for item in support.values()},
            "Inherited receipt map was not included by the independent reviewer")
    selected_support = {
        (str(Path(item["path"]).resolve()), item["sha256"]) for item in support.values()
    }
    require(len(inherited.get("modules", {})) == 2895,
            "The inherited raw-receipt map does not cover every inherited module")
    inherited_modes = {True: 0, False: 0}
    for module, item in inherited["modules"].items():
        require(isinstance(item.get("warningAsError"), bool),
                "Inherited warning mode is missing: " + module)
        inherited_modes[item["warningAsError"]] += 1
        for kind in ("receipt", "log"):
            part = item[kind]
            require((str(Path(part["path"]).resolve()), part["sha256"]) in selected_support,
                    "Reviewed inherited raw body was omitted: " + module + " " + kind)
            require(identity(part["path"]) == {key: part[key] for key in ("bytes", "sha256")},
                    "Inherited raw body identity differs: " + module + " " + kind)
    require(inherited_modes == {True: 38, False: 2857}, "Inherited warning-mode totals differ")
    final_closure_path = state / "final-recovered-effective-closure.json"
    final_closure = read_json(final_closure_path)
    require(final_closure.get("status") == "passed" and final_closure.get("errors") == []
            and final_closure.get("final_after_fresh_runs") is True
            and final_closure.get("cached_project_modules") == 2895
            and final_closure.get("external_modules") == 8290
            and final_closure.get("verified_module_count") == 11185
            and final_closure.get("actual_lookup_files_checked") == 78295,
            "Final full inherited-byte review has not passed")
    require(identity(final_closure_path)["sha256"] in {item["sha256"] for item in support.values()},
            "Final inherited-byte report was not included by the independent reviewer")

    add("review/executable-review.json", review_path, role="executable-review")
    add("review/mathematical-acceptance.json", math_path, role="mathematical-acceptance")
    add("helpers/check_evidence.py", checker, review["checker_sha256"], "checker")
    add("helpers/pack_publication.py", Path(__file__), role="storage-helper")
    helper_paths = {
        "common_driver_sha256": (repo / "tools/lean/ci.py", "helpers/ci.py"),
        "runner_sha256": (state / "run_owned.py", "helpers/run_owned.py"),
        "launcher_sha256": (state / "serialized_lean.py", "helpers/serialized_lean.py"),
    }
    seen_tags = set()
    for module, row in sorted(review["runs"].items()):
        tag = row["tag"]
        require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", tag) is not None
                and tag not in seen_tags, "Invalid or duplicate selected run tag")
        seen_tags.add(tag)
        run = state / "runs" / tag
        fresh = read_json(run / "fresh-artifacts.json")
        invocation = read_json(run / "invocation.json")
        results = read_json(run / "strict-results.json")
        require(fresh.get("module") == module and fresh.get("tag") == tag
                and Path(fresh["run"]).resolve() == run.resolve(),
                "Fresh run identity mismatch: " + tag)
        require(len(results.get("records", [])) == 1, "Missing unique compiler receipt: " + tag)
        native = results["records"][0]
        require(native.get("module") == module and native.get("status") == "passed"
                and native.get("exit_code") == 0 and native.get("inputs_stable") is True
                and native.get("compiler_sha256") == COMPILER,
                "Actual strict success is absent: " + tag)
        command = native["compiler_command"]
        require(all(flag in command for flag in ("-DwarningAsError=true", "-j1", "-M8192")),
                "Missing strict compiler flags: " + tag)
        require(invocation.get("fresh_root_parts_absent_before_launch") is True,
                "Fresh output absence was not recorded: " + tag)
        expected_source = repo / (EVIDENCE + "/referee/Check.lean") if module == CONSUMER \
            else repo / (module.replace(".", "/") + ".lean")
        require(Path(row["source"]).resolve() == expected_source.resolve()
                and fresh["source_sha256"] == native["source_sha256"] == row["source_sha256"],
                "Reviewed source binding mismatch: " + tag)
        source("proof-source/" + expected_source.relative_to(repo).as_posix(),
               expected_source, row["source_sha256"])
        stem = run / "strict" / module.replace(".", "/")
        expected_outputs = {str(stem) + suffix for suffix in PARTS}
        require(set(fresh["outputs_sha256"]) == expected_outputs
                and fresh["outputs_sha256"] == row["outputs_sha256"],
                "Exactly six reviewed native outputs are required: " + tag)
        native_outputs = {
            str(Path(path) if Path(path).is_absolute() else run / path): digest
            for path, digest in native["outputs_sha256"].items()
        }
        require(native_outputs == fresh["outputs_sha256"],
                "Strict and fresh output inventories differ: " + tag)
        for path, digest in sorted(fresh["outputs_sha256"].items()):
            actual = Path(path)
            require(actual.is_file() and not actual.is_symlink(),
                    "An actual fresh body is absent or replaced by a link: " + path)
            add("fresh/runs/" + tag + "/" + actual.relative_to(run).as_posix(),
                actual, digest, "fresh-output")
        metadata = row["metadata_sha256"]
        mandatory_metadata = {
            "fresh-artifacts.json", "six-part-inputs-before.json",
            "six-part-inputs.json", "strict-results.json", "invocation.json",
            "resolved-inputs-verification.json", module + ".log",
        }
        require(mandatory_metadata.issubset(metadata), "Reviewed raw metadata is incomplete: " + tag)
        require(fresh["six_part_inputs_sha256"] == metadata["six-part-inputs.json"]
                and fresh["strict_results_sha256"] == metadata["strict-results.json"],
                "Fresh record no longer binds the selected raw receipts: " + tag)
        for name, digest in sorted(metadata.items()):
            require("/" not in name and "\\" not in name, "Unexpected metadata basename")
            path = run / ("logs/" + name if name.endswith(".log") else name)
            add("fresh/runs/" + tag + "/" + path.relative_to(run).as_posix(),
                path, digest, "fresh-log" if name.endswith(".log") else "fresh-receipt")
        plan = read_json(run / "plan.json")
        require(plan.get("roots") == [module]
                and plan.get("source_sha256", {}).get(module) == row["source_sha256"],
                "Frozen per-run source plan is incomplete: " + tag)
        add("fresh/runs/" + tag + "/plan.json", run / "plan.json", role="fresh-plan")
        operations = row.get("matching_operational_records", {})
        require(operations, "Actual successful native launch record is absent: " + tag)
        for path, digest in sorted(operations.items()):
            path = Path(path)
            require(path.resolve().is_relative_to((state / "operational").resolve()),
                    "Operational record is outside the private validation state")
            operational = read_json(path)
            require(operational.get("lean_was_launched") is True
                    and operational.get("exit_code") == 0
                    and operational.get("command") == command
                    and operational.get("compiler_sha256") == COMPILER,
                    "Native launch record is not a successful actual execution: " + tag)
            add("fresh/operational/" + path.name, path, digest, "native-launch")
        for field, (path, name) in helper_paths.items():
            require(field in invocation, "Harness identity absent: " + field)
            add(name, path, invocation[field], "compiler-harness")
        fresh_roots[module] = {
            "kind": "implementation" if module in IMPLEMENTATIONS else
                    "prerequisite" if module in PREREQUISITES else
                    "audit" if module == AUDIT else "independent-consumer",
            "tag": tag, "source_sha256": row["source_sha256"],
            "historical_plan_source_commit": plan.get("source_commit"),
            "native_receipt": "fresh/runs/" + tag + "/strict-results.json",
            "outputs": {
                "fresh/runs/" + tag + "/" + Path(path).relative_to(run).as_posix(): digest
                for path, digest in sorted(fresh["outputs_sha256"].items())
            },
        }

    for name in CONFIGS:
        source("proof-source/" + name, repo / name)
    source("proof-source/" + MANUSCRIPT, repo / MANUSCRIPT)
    source(CONTRIBUTION, repo / CONTRIBUTION)
    require(sum(item["role"] == "fresh-output" for item in files.values()) == 54,
            "The packet does not contain all 54 actual fresh output bodies")
    require(len(files) <= MAX_FILES and sum(item["bytes"] for item in files.values()) <= MAX_TOTAL,
            "Selected evidence exceeds bounded packet limits")
    context = {
        "proof_source_commit": commit,
        "proof_source_tree": git(repo, "rev-parse", commit + "^{tree}").decode().strip(),
        "source_sha256": sources, "compiler_sha256": COMPILER,
        "fresh_counts": {"implementation_roots": 4, "audit_roots": 1,
                         "independent_consumer_roots": 1, "uncached_prerequisite_roots": 3,
                         "total_roots": 9, "actual_output_parts": 54},
        "fresh_roots": fresh_roots, "audit_totals": total,
        "consumer_axioms": review["consumer_axioms"],
        "executable_review_sha256": identity(review_path)["sha256"],
        "mathematical_acceptance_sha256": identity(math_path)["sha256"],
        "accepted_scope": verdict["accepted_scope"],
        "original_action": ACTION, "original_action_status_retained": "Open",
        "not_established": verdict["not_established"],
        "inherited_scope": {
            "project_modules": 2895, "historically_strict": 38,
            "historically_ordinary": 2857, "external_package_modules": 8290,
            "verified_source_and_artifact_files": 78295,
            "whole_project_fresh_rebuild": False,
            "explanation": "Inherited receipt modes remain inherited provenance. Only the nine named roots were freshly compiled for this contribution. The standard runtime remains explicitly trusted, with authenticated distribution and component identities.",
        },
        "source_binding": "Every selected proof/configuration/manuscript source matched its exact Git object at proof_source_commit. Individual historical plan commits and receipt bytes are preserved.",
        "publication_boundary": "Only explicitly reviewed evidence was selected. Curated compiler/path environment and selected text were screened for common credential and signed-download-URL patterns; no whole environment or transport download response is included.",
        "text_files_screened": scanned,
    }
    return {"schema": PLAN_SCHEMA, "context": context, "files": files,
            "part_bytes": args.part_bytes,
            "uncompressed_file_bytes": sum(item["bytes"] for item in files.values())}


class PartWriter:
    def __init__(self, root, limit):
        self.root, self.limit = root, limit
        (root / "payload.parts").mkdir()
        self.buffer = bytearray()
        self.parts, self.count, self.digest = [], 0, hashlib.sha256()

    def write(self, data):
        self.digest.update(data)
        self.count += len(data)
        self.buffer.extend(data)
        while len(self.buffer) >= self.limit:
            self.emit(bytes(self.buffer[:self.limit]))
            del self.buffer[:self.limit]
        return len(data)

    def emit(self, data):
        name = f"payload.parts/part-{len(self.parts):04d}"
        with (self.root / name).open("xb") as stream:
            stream.write(data)
        self.parts.append({"path": name, "bytes": len(data),
                           "sha256": hashlib.sha256(data).hexdigest()})

    def tell(self):
        return self.count

    def flush(self):
        pass

    def finish(self):
        if self.buffer:
            self.emit(bytes(self.buffer))
            self.buffer.clear()
        return {"bytes": self.count, "sha256": self.digest.hexdigest()}


class PartReader:
    def __init__(self, root, parts):
        self.root, self.parts, self.index, self.stream = root, parts, 0, None

    def read(self, size=-1):
        require(size >= 0, "Unbounded compressed archive read is forbidden")
        result = bytearray()
        while len(result) < size:
            if self.stream is None:
                if self.index == len(self.parts):
                    break
                self.stream = (self.root / self.parts[self.index]["path"]).open("rb")
                self.index += 1
            chunk = self.stream.read(size - len(result))
            if chunk:
                result.extend(chunk)
            else:
                self.stream.close()
                self.stream = None
        return bytes(result)

    def close(self):
        if self.stream is not None:
            self.stream.close()


def verify(root, extract=None):
    root = root.resolve()
    index = read_json(root / "index.json")
    require(index.get("schema") == SCHEMA, "Wrong storage schema")
    entries = index["entries"]
    require(isinstance(entries, dict) and len(entries) <= MAX_FILES, "Invalid entry inventory")
    require(all(safe_name(name) == name for name in entries), "Unsafe entry inventory")
    require(all(isinstance(item["bytes"], int) and item["bytes"] >= 0
                and re.fullmatch(r"[0-9a-f]{64}", item["sha256"]) for item in entries.values()),
            "Invalid entry identities")
    require(sum(item["bytes"] for item in entries.values()) <= MAX_TOTAL, "Oversized entry inventory")
    verifier = index["verifier"]
    require(identity(root / safe_name(verifier["path"])) ==
            {key: verifier[key] for key in ("bytes", "sha256")}, "Verifier identity changed")
    require(index["part_bytes"] in {PART_BYTES, 1024 * 1024}, "Invalid part bound")
    combined, size = hashlib.sha256(), 0
    for i, part in enumerate(index["parts"]):
        name = safe_name(part["path"])
        require(name == f"payload.parts/part-{i:04d}", "Unordered or duplicate part")
        path = root / name
        require(path.is_file() and not path.is_symlink(), "Missing or linked part")
        require(0 < part["bytes"] <= index["part_bytes"]
                and (i == len(index["parts"]) - 1 or part["bytes"] == index["part_bytes"]),
                "Invalid part length")
        h, n = hashlib.sha256(), 0
        with path.open("rb") as stream:
            while chunk := stream.read(1024 * 1024):
                h.update(chunk)
                combined.update(chunk)
                n += len(chunk)
        require({"bytes": n, "sha256": h.hexdigest()} ==
                {key: part[key] for key in ("bytes", "sha256")}, "Part identity mismatch: " + name)
        size += n
    require({"bytes": size, "sha256": combined.hexdigest()} == index["payload"],
            "Combined compressed payload mismatch")
    destination, stage = None, None
    if extract is not None:
        destination = extract.absolute()
        require(not destination.exists() and not destination.is_symlink(),
                "Extraction destination must not exist")
        destination.parent.mkdir(parents=True, exist_ok=True)
        stage = Path(tempfile.mkdtemp(prefix=".evidence-extract-", dir=destination.parent))
    reader, seen, uncompressed = PartReader(root, index["parts"]), set(), 0
    try:
        with tarfile.open(fileobj=reader, mode="r|gz") as archive:
            for info in archive:
                name = safe_name(info.name)
                require(info.isfile() and name in entries and name not in seen,
                        "Unexpected, duplicate, or non-regular archive entry: " + name)
                expected = entries[name]
                require(info.size == expected["bytes"], "Entry size differs: " + name)
                seen.add(name)
                uncompressed += info.size
                require(uncompressed <= MAX_TOTAL, "Oversized decompressed evidence")
                target = None
                if stage is not None:
                    path = stage / name
                    require(path.resolve().is_relative_to(stage.resolve()), "Extraction path escape")
                    path.parent.mkdir(parents=True, exist_ok=True)
                    target = path.open("xb")
                h, count = hashlib.sha256(), 0
                source = archive.extractfile(info)
                require(source is not None, "Missing regular entry body")
                try:
                    with source:
                        while chunk := source.read(1024 * 1024):
                            h.update(chunk)
                            count += len(chunk)
                            if target is not None:
                                target.write(chunk)
                finally:
                    if target is not None:
                        target.close()
                require({"bytes": count, "sha256": h.hexdigest()} == expected,
                        "Actual entry bytes differ: " + name)
        require(seen == set(entries), "Some declared entries are absent")
        require(uncompressed == index["uncompressed_file_bytes"], "Uncompressed inventory size differs")
        if destination is not None:
            require(not destination.exists(), "Extraction destination appeared during verification")
            stage.rename(destination)
            stage = None
    finally:
        reader.close()
        if stage is not None:
            shutil.rmtree(stage)
    return index


def pack(plan, destination):
    destination = destination.absolute()
    require(not destination.exists() and not destination.is_symlink(), "Packet destination already exists")
    destination.parent.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix=".evidence-pack-", dir=destination.parent))
    try:
        writer = PartWriter(stage, plan["part_bytes"])
        entries = {name: {key: item[key] for key in ("bytes", "sha256")}
                   for name, item in sorted(plan["files"].items())}
        with gzip.GzipFile(fileobj=writer, mode="wb", mtime=0, compresslevel=9, filename="") as compressed:
            with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as archive:
                for name, item in sorted(plan["files"].items()):
                    path = Path(item["path"])
                    require(identity(path) == entries[name], "Selected input changed before packing: " + name)
                    info = tarfile.TarInfo(name)
                    info.size, info.mode, info.mtime = item["bytes"], 0o644, 0
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    with path.open("rb") as source:
                        archive.addfile(info, source)
                    require(identity(path) == entries[name], "Selected input changed during packing: " + name)
        payload = writer.finish()
        script = stage / "evidence_archive.py"
        shutil.copyfile(Path(__file__), script)
        index = {
            "schema": SCHEMA, "scope": "Storage integrity; the preserved independent verdict defines the finite accepted mathematical scope.",
            "context": plan["context"], "payload": payload, "parts": writer.parts,
            "part_bytes": plan["part_bytes"], "entries": entries,
            "uncompressed_file_bytes": plan["uncompressed_file_bytes"],
            "verifier": dict(identity(script), path=script.name),
        }
        (stage / "index.json").write_bytes(pretty(index))
        verify(stage)
        readme = (
            "# Continuation invariant-area build certificate\n\n"
            "This packet preserves nine actual fresh strict compilations and all 54 output parts, "
            "with unchanged raw logs, receipts, plans, proof sources, compiler harnesses, complete "
            "authenticated inventories and independent reviews. The four implementation roots, "
            "one exhaustive audit, one independent consumer and three previously uncached prerequisites "
            "are distinguished in the manifest.\n\n"
            "The inherited project inventory has 2,895 modules: 38 historically strict and 2,857 "
            "historically ordinary. It remains inherited evidence. The 8,290 external-package modules "
            "and the explicitly trusted runtime are recorded separately. This contribution did not "
            "freshly rebuild the whole project.\n\n"
            "The accepted claim is the finite capped-chain invariant-area attachment described in "
            "review/mathematical-acceptance.json after extraction. The broader class-identification "
            "action remains Open; the preserved verdict lists the remaining obligations.\n\n"
            "## Verify and extract\n\n"
            "    python3 evidence_archive.py verify .\n"
            "    python3 evidence_archive.py verify . --extract /absolute/new/extraction-directory\n\n"
            "The destination must not exist. Verification checks each compressed part, the combined "
            "payload and every regular archive entry before making an extraction available. It does "
            "not rerun Lean or independently decide the mathematical claim. The payload is also an "
            "ordinary gzip-compressed tar archive. Part order and exact SHA-256 values are in index.json.\n\n"
            f"Compressed payload: {payload['bytes']} bytes; SHA-256 {payload['sha256']}.\n\n"
            "Archived compiler records preserve their original local paths as provenance. The storage "
            "verifier is portable; compiler replay additionally requires an explicit equivalent source, "
            "runtime and dependency layout. The outer verification record binds this index and manifest "
            "without introducing a self-referential archive digest.\n"
        )
        (stage / "README.md").write_text(readme)
        manifest = {
            "schema": "continuation-invariant-area-build-certificate/v1",
            "status": "fresh-checks-and-independent-finite-scope-review-passed",
            "context": plan["context"],
            "archive": {"format": "tar.gz split into ordered raw byte parts",
                        "compressed_payload": payload, "part_bytes": plan["part_bytes"],
                        "parts": writer.parts, "files": len(entries),
                        "uncompressed_file_bytes": plan["uncompressed_file_bytes"],
                        "index": dict(identity(stage / "index.json"), path="index.json")},
            "storage_verifier": dict(identity(script), path=script.name),
            "readme": dict(identity(stage / "README.md"), path="README.md"),
        }
        (stage / "manifest.json").write_bytes(pretty(manifest))
        require(not destination.exists(), "Packet destination appeared during packing")
        stage.rename(destination)
        stage = None
        return {"directory": str(destination), "files": len(entries), "payload": payload,
                "parts": len(writer.parts), "index": identity(destination / "index.json"),
                "manifest": identity(destination / "manifest.json")}
    finally:
        if stage is not None:
            shutil.rmtree(stage)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("plan", "pack"):
        sub = commands.add_parser(command)
        sub.add_argument("--repo", type=Path, default=Path("/jain-work-776a7921609f/repo"))
        sub.add_argument("--state", type=Path, default=Path("/jain-work-776a7921609f/validation"))
        sub.add_argument("--review", type=Path, required=True)
        sub.add_argument("--mathematical-review", type=Path, required=True)
        sub.add_argument("--source-commit", required=True)
        sub.add_argument("--part-bytes", type=int, default=PART_BYTES, choices=(PART_BYTES, 1024 * 1024))
        sub.add_argument("--out", type=Path, required=True)
    check = commands.add_parser("verify")
    check.add_argument("directory", type=Path)
    check.add_argument("--extract", type=Path)
    args = parser.parse_args()
    if args.command == "verify":
        value = verify(args.directory, args.extract)
        print(json.dumps({"schema": value["schema"], "verified_files": len(value["entries"]),
                          "payload": value["payload"], "scope": "Byte integrity only."}, indent=2))
    else:
        plan = collect(args)
        if args.command == "plan":
            require(not args.out.exists(), "Plan output already exists")
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_bytes(pretty(plan))
            print(json.dumps({"plan": str(args.out), "files": len(plan["files"]),
                              "uncompressed_bytes": plan["uncompressed_file_bytes"],
                              "part_bytes": plan["part_bytes"], "archive_created": False}, indent=2))
        else:
            print(json.dumps(pack(plan, args.out), indent=2))


if __name__ == "__main__":
    main()
