#!/usr/bin/env python3
"""Independently reopen the original PR134 evidence ZIP; never rerun Lean.

This is a new reconstruction, not the lost historical verifier. Successful
verification establishes evidence consistency only; mathematical/original-
contract acceptance requires its separate independent review. Failed producer
packets may be checked for consistency, but never receive fresh-check credit.

With --evidence-dir, run/artifact/Git metadata must have been independently
retrieved from GitHub, not supplied by the proof producer. Otherwise gh retrieves
those records and the exact original ZIP using the caller's read-only token.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import tempfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-equation-continuity-20261209-830f"
ACTION = "continuation-maps--breaking-equation-continuity"
PREFIX = "JainFirst.Unconditional.ContinuationEquationContinuity."
AUDIT = PREFIX + "Audit"
SPEC = "ci/lean/contributions/continuation-equation-continuity-20261209-830f.json"
WORKFLOW = ".github/workflows/continuation-equation-continuity-check-830f.yml"
WRAPPER = "tools/lean/continuation_equation_continuity_evidence_830f.py"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
PARTS = {".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"}
STD3 = {"propext", "Classical.choice", "Quot.sound"}
HASH = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
MANIFEST_SCHEMA = "continuation-equation-continuity-scoped-check-evidence-830f/v1"
REPORT_SCHEMA = "independent-hosted-evidence-review-830f/reconstruction-v1"
GOOD = "strict-roots-passed-review-required"
BUDGET = 384 * 1024**2
# Independently reviewed immutable Git blobs, common to run12 and 6739f28.
# Revisions require an explicit source review, never a permissive fallback.
PINS = {
    "tools/lean/ci.py": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
    "tools/lean/lean_gate.py": "6ca3bf0ddf9629f721a4c1c494534d33da641d4b",
    WRAPPER: "1990dbfb0bc0c5c74ac3df49f72c73f3d1c80ae5",
    WORKFLOW: "dda7ee7ec9f96cbe5845cabf24fb61ffce07351f",
    SPEC: "34637f8f0330fb13d619571428a6630fedc696eb",
    AUDIT.replace(".", "/") + ".lean": "4578622822b4e46ebbb872bfda40b0b571324adc",
}
EXPECTED_IDENTITY = {
    "schema": "jain-lean-checkpoint-v1", "platform": "Linux", "architecture": "x86_64",
    "compiler_sha256": "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00",
    "compiler_version": "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit "
                        "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)",
    "lake_version": "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)",
    "configuration": {
        "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
        "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
        "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    },
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(data):
    def invalid_constant(value):
        raise ValueError("Nonfinite JSON number: " + value)
    return json.loads(data, object_pairs_hook=unique_pairs, parse_constant=invalid_constant)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def file_sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_exact(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.is_file() and not path.is_symlink() and path.read_bytes() == data,
                "Refusing to overwrite different bytes: " + str(path))
    else:
        with path.open("xb") as stream:
            stream.write(data)


def write_json(path, value):
    write_exact(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


def safe_name(name):
    if not isinstance(name, str) or not name or "\\" in name or "\0" in name:
        return False
    path = PurePosixPath(name)
    return not path.is_absolute() and ".." not in path.parts and path.as_posix() == name


def absolute(name):
    require(isinstance(name, str) and name.startswith("/") and safe_name(name[1:]),
            "Unsafe/nonabsolute recorded path: " + repr(name))
    return PurePosixPath(name)


def indexed(rows, key, label):
    result = {}
    require(isinstance(rows, list), "Expected list of " + label)
    for row in rows:
        require(isinstance(row, dict) and key in row, "Malformed " + label)
        require(row[key] not in result, "Duplicate " + label + ": " + str(row[key]))
        result[row[key]] = row
    return result


def verify_archive(outer, metadata):
    """Hash original ZIP bytes and every exact regular member; never extract paths."""
    require(outer.is_file() and not outer.is_symlink(), "Missing or linked original ZIP")
    require(outer.stat().st_size == metadata["size_in_bytes"], "Original ZIP byte length")
    require(metadata["digest"] == "sha256:" + file_sha(outer), "Original ZIP provider digest")
    require(outer.stat().st_size <= 132 * 1024**2, "Oversize outer ZIP")
    with zipfile.ZipFile(outer) as archive:
        entries = archive.infolist()
        names = [entry.filename for entry in entries]
        require(len(names) == len(set(names)) == 3 and
                set(names) == {"manifest.json", "evidence.tar.gz", "evidence.sha256"},
                "Original ZIP inventory")
        for entry in entries:
            mode = entry.external_attr >> 16
            require(safe_name(entry.filename) and not entry.is_dir() and
                    (stat.S_IFMT(mode) in (0, stat.S_IFREG)) and not entry.flag_bits & 1,
                    "Unsafe/nonregular/encrypted ZIP member")
            limit = 128 * 1024**2 if entry.filename == "evidence.tar.gz" else 8 * 1024**2
            require(0 <= entry.file_size <= limit, "Oversize ZIP member")
        outer_bytes = {entry.filename: archive.read(entry) for entry in entries}
    manifest_bytes = outer_bytes["manifest.json"]
    manifest = decode(manifest_bytes)
    require(manifest["schema"] == MANIFEST_SCHEMA, "Unknown manifest schema")
    inventory = manifest["files"]
    require(isinstance(inventory, dict), "Invalid manifest inventory")
    for name, info in inventory.items():
        require(safe_name(name) and name.startswith(("run/", "source/")), "Unsafe inventory name")
        require(isinstance(info, dict) and set(info) == {"bytes", "sha256"} and
                type(info["bytes"]) is int and info["bytes"] >= 0 and
                isinstance(info["sha256"], str) and HASH.fullmatch(info["sha256"]),
                "Malformed inventory binding: " + name)
    total = sum(info["bytes"] for info in inventory.values())
    require(type(manifest["uncompressed_bytes"]) is int and
            manifest["uncompressed_bytes"] == total <= BUDGET, "Inventory size total/budget")
    tar_bytes = outer_bytes["evidence.tar.gz"]
    require(outer_bytes["evidence.sha256"] == (sha(tar_bytes) + "  evidence.tar.gz\n").encode(),
            "Inner archive SHA256 receipt")
    small, seen = {}, set()
    with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r|gz") as archive:
        for member in archive:
            require(member.name not in seen and len(seen) <= len(inventory), "Duplicate/extra tar member")
            seen.add(member.name)
            require(member.isfile() and safe_name(member.name) and not member.issparse(),
                    "Unsafe/nonregular tar member")
            require(member.name in inventory or member.name == "manifest.json", "Tar inventory mismatch")
            expected = ({"bytes": len(manifest_bytes), "sha256": sha(manifest_bytes)}
                        if member.name == "manifest.json" else inventory[member.name])
            require(member.size == expected["bytes"], "Tar member byte length: " + member.name)
            keep = member.name == "manifest.json" or member.name.startswith("source/") or \
                member.name.endswith(".json") or member.name == f"run/logs/{AUDIT}.log"
            stream = archive.extractfile(member)
            digest, chunks = hashlib.sha256(), []
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(block)
                if keep:
                    chunks.append(block)
            require(digest.hexdigest() == expected["sha256"], "Tar member hash: " + member.name)
            if keep:
                data = b"".join(chunks)
                if member.name == "manifest.json":
                    require(data == manifest_bytes, "Inner/outer manifest bytes")
                else:
                    small[member.name] = data
    require(seen == set(inventory) | {"manifest.json"}, "Missing tar inventory member")
    return manifest, small, outer_bytes


def gh_json(path):
    result = subprocess.run(["gh", "api", "--method", "GET", path],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    require(result.returncode == 0, "Authenticated GitHub GET failed: " + path)
    return decode(result.stdout)


def acquire(args):
    """External metadata is a separate trust input, never read from the proof ZIP."""
    directory = args.evidence_dir or (args.output_dir / "original")
    directory.mkdir(parents=True, exist_ok=True)
    run_path, artifact_path = directory / "run-metadata.json", directory / "artifact-metadata.json"
    if not run_path.exists():
        write_json(run_path, gh_json(f"repos/{REPOSITORY}/actions/runs/{args.run_id}"))
    run = decode(run_path.read_bytes())
    if not artifact_path.exists():
        artifacts = []
        page = 1
        while True:
            response = gh_json(f"repos/{REPOSITORY}/actions/runs/{args.run_id}/artifacts?per_page=100&page={page}")
            artifacts.extend(response["artifacts"])
            if len(artifacts) >= response["total_count"]:
                break
            require(response["artifacts"] and page < 100, "Incomplete artifact pagination")
            page += 1
        name = f"continuation-equation-continuity-check-830f-{args.run_id}-{args.expected_attempt}"
        matches = [item for item in artifacts if item["name"] == name]
        require(len(matches) == 1, "Missing/ambiguous exact-attempt artifact")
        write_json(artifact_path, matches[0])
    metadata = decode(artifact_path.read_bytes())
    verify_producer_metadata(run, metadata, args)
    outer = directory / "evidence.zip"
    if not outer.exists():
        with outer.open("xb") as stream:
            result = subprocess.run(["gh", "api", "--method", "GET",
                f"repos/{REPOSITORY}/actions/artifacts/{metadata['id']}/zip"],
                stdout=stream, stderr=subprocess.PIPE, check=False)
        require(result.returncode == 0, "Original artifact download failed")
    return directory, run, metadata, outer


def verify_producer_metadata(run, artifact, args):
    require(run["id"] == args.run_id and run["run_attempt"] == args.expected_attempt,
            "Producer run ID/attempt")
    require(run["status"] == "completed" and run["conclusion"] in
            {"success", "failure", "cancelled", "timed_out", "action_required"},
            "Producer has not completed or has an unknown conclusion")
    require(run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPOSITORY and
            run["event"] == "pull_request" and run["path"] == WORKFLOW and
            run["head_branch"] == BRANCH and run["head_sha"] == args.expected_head,
            "Unexpected producer repository/event/workflow/immutable head")
    require(any(item["number"] == 134 for item in run["pull_requests"]), "Producer is not PR134")
    # Nested pull_requests[].head.sha is mutable; deliberately do not use it.
    require(type(artifact["id"]) is int and artifact["id"] > 0 and artifact["expired"] is False,
            "Missing/expired original artifact")
    require(args.expected_artifact_id is None or artifact["id"] == args.expected_artifact_id,
            "Unexpected original artifact ID")
    require(artifact["name"] ==
            f"continuation-equation-continuity-check-830f-{args.run_id}-{args.expected_attempt}",
            "Artifact does not belong to the exact run attempt")
    require(artifact["url"] == f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{artifact['id']}" and
            artifact["archive_download_url"] == artifact["url"] + "/zip", "Artifact API location")
    linked = artifact["workflow_run"]
    require(linked["id"] == args.run_id and linked["head_sha"] == args.expected_head and
            linked["head_branch"] == BRANCH and linked["repository_id"] == run["repository"]["id"] and
            linked["head_repository_id"] == run["head_repository"]["id"], "Artifact/run crosslink")


def git_bindings(directory, manifest):
    commit = manifest["source_commit"]
    require(isinstance(commit, str) and COMMIT.fullmatch(commit), "Checked commit format")
    path = directory / "git-bindings.json"
    if not path.exists():
        obj = gh_json(f"repos/{REPOSITORY}/git/commits/{commit}")
        require(obj["sha"] == commit, "Git commit response")
        parents = [parent["sha"] for parent in obj["parents"]]
        require(len(parents) == 2, "Checked integration parent count")
        base = gh_json(f"repos/{REPOSITORY}/git/commits/{parents[0]}")
        trees = []
        for tree in (obj["tree"]["sha"], base["tree"]["sha"]):
            response = gh_json(f"repos/{REPOSITORY}/git/trees/{tree}?recursive=1")
            require(response["sha"] == tree and response["truncated"] is False, "Incomplete Git tree")
            items = indexed(response["tree"], "path", "Git tree path")
            trees.append({name: row["sha"] for name, row in items.items()
                          if row["type"] == "blob" and row["mode"] in ("100644", "100755")})
        write_json(path, {
            "schema": "independent-github-integration-source-bindings-830f/v1",
            "source": "Authenticated GitHub GET; immutable commit and complete recursive Git trees",
            "api_commit_url": f"https://api.github.com/repos/{REPOSITORY}/git/commits/{commit}",
            "commit": commit, "tree": obj["tree"]["sha"], "parents": parents,
            "files": trees[0], "base_files": trees[1],
        })
    ancestry = directory / "event-base-ancestry.json"
    producer = manifest["producer"]
    if not ancestry.exists():
        endpoint = f"repos/{REPOSITORY}/compare/{producer['BASE_SHA']}...{producer['CHECKED_BASE_SHA']}?page=2&per_page=1"
        write_json(ancestry, {"source_url": "https://api.github.com/" + endpoint,
                             "response": gh_json(endpoint)})
    return decode(path.read_bytes()), decode(ancestry.read_bytes())


def parse_scopes(source, roots):
    start = source.index("  let scopes : Array (Name × Array (Name × String)) := #[")
    end = source.index("  unless scopes.size == 56 do", start)
    expected, owner = {}, None
    tick = chr(96)
    for line in source[start:end].splitlines()[1:]:
        match = re.search(r"\(" + tick + r"([^ ,]+), #\[", line)
        if match:
            owner = match[1]
            require(owner not in expected, "Duplicate source audit owner")
            expected[owner] = {}
        else:
            match = re.search(r"\(" + tick + r'([^ ,]+), "(definition|theorem|inductive)"\)', line)
            if match:
                require(owner is not None and match[1] not in expected[owner], "Duplicate source audit head")
                expected[owner][match[1]] = match[2]
    required = [(name, owner, kind) for owner, names in expected.items() for name, kind in names.items()]
    require(len(expected) == 56 and set(expected) == set(roots) - {AUDIT}, "Audit owner census")
    require(len(required) == len({row[0] for row in required}) == 365, "Audit public-head census")
    for qualifier in ("public import", "import all"):
        imports = re.findall(r"^" + qualifier + r"\s+(\S+)\s*$", source, re.MULTILINE)
        require(len(imports) == 56 and set(imports) == set(expected), "Audit direct import census")
    return expected


def verify_bindings(manifest, small, run, args, bindings, ancestry):
    inventory = manifest["files"]
    producer = manifest["producer"]
    commit = manifest["source_commit"]
    require(isinstance(commit, str) and COMMIT.fullmatch(commit), "Checked commit format")
    expected_producer = {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(args.run_id),
        "GITHUB_RUN_ATTEMPT": str(args.expected_attempt), "GITHUB_WORKFLOW_SHA": commit,
        "GITHUB_EVENT_NAME": "pull_request", "GITHUB_SHA": commit,
        "PR_HEAD_SHA": args.expected_head, "PR_NUMBER": "134", "PR_HEAD_REF": BRANCH,
    }
    require(set(producer) == set(expected_producer) | {"BASE_SHA", "CHECKED_BASE_SHA"} and
            all(producer[k] == value for k, value in expected_producer.items()), "Archived producer bindings")
    require(all(COMMIT.fullmatch(producer[k]) for k in ("BASE_SHA", "CHECKED_BASE_SHA")),
            "Producer base commit format")
    require(bindings["schema"] == "independent-github-integration-source-bindings-830f/v1" and
            bindings["commit"] == commit and
            bindings["api_commit_url"] == f"https://api.github.com/repos/{REPOSITORY}/git/commits/{commit}" and
            bindings["parents"] == [producer["CHECKED_BASE_SHA"], args.expected_head] and
            COMMIT.fullmatch(bindings["tree"]), "Independent integration Git bindings")
    compare = ancestry["response"]
    expected_compare = f"https://api.github.com/repos/{REPOSITORY}/compare/{producer['BASE_SHA']}...{producer['CHECKED_BASE_SHA']}"
    require(ancestry["source_url"].split("?")[0] == expected_compare and
            compare["status"] in ("ahead", "identical") and compare["behind_by"] == 0 and
            compare["merge_base_commit"]["sha"] == producer["BASE_SHA"] and
            compare["base_commit"]["sha"] == producer["BASE_SHA"], "Event/actual base ancestry")
    spec = decode(small["source/" + SPEC])
    roots = sorted(set(spec["roots"] + spec["audits"]))
    require(spec["action"] == ACTION and spec["audits"] == [AUDIT] and
            spec["roots"] == sorted(set(spec["roots"])) and len(spec["roots"]) == 56 and
            AUDIT not in spec["roots"] and all(name.startswith(PREFIX) for name in roots),
            "Contribution scope")
    require(manifest["action"] == ACTION and manifest["owned_roots"] == roots and
            manifest["audit_roots"] == [AUDIT] and
            manifest["acceptance"] == "compiler-evidence-only-independent-axiom-and-original-contract-review-required" and
            manifest["borrowed_dependency_files_included"] is False, "Manifest scope/acceptance")
    required_sources = {module.replace(".", "/") + ".lean" for module in roots} | set(CONFIGS) | set(PINS)
    require({name[7:] for name in inventory if name.startswith("source/")} == required_sources,
            "Exact archived source inventory")
    bound_files = bindings["files"]
    prefix_path = PREFIX.replace(".", "/")
    require({path[:-5].replace("/", ".") for path in bound_files
             if path.startswith(prefix_path) and path.endswith(".lean")} == set(roots),
            "Integration tree owned-source census")
    for path in required_sources:
        data = small["source/" + path]
        require(blob_sha(data) == bound_files.get(path), "Archived bytes differ from immutable Git tree: " + path)
        if path in PINS:
            require(blob_sha(data) == PINS[path], "Unreviewed common gate/audit/workflow/specification: " + path)
    for path in (*CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py"):
        require(bound_files[path] == bindings["base_files"].get(path), "Common gate/config changed from actual base")
    identity = manifest["identity"]
    require(identity == EXPECTED_IDENTITY, "Unreviewed compiler/platform/configuration identity")
    require(identity["configuration"] == {p: sha(small["source/" + p]) for p in CONFIGS},
            "Archived configuration hashes")
    plan, summary = decode(small["run/plan.json"]), decode(small["run/summary.json"])
    require(plan["schema"] == summary["schema"] == "jain-lean-checkpoint-v1" and
            summary["plan"] == plan and plan["source_commit"] == commit and
            summary["identity"] == identity and summary["acceptance"] == "none", "Common plan/summary identity")
    require(plan["action"] == ACTION and plan["roots"] == roots and plan["audits"] == [AUDIT] and
            plan["whole_project"] is False and
            plan["base"] == plan["comparison_base"] == producer["CHECKED_BASE_SHA"], "Exact planned scope/base")
    require(plan["source_sha256"] == {m: sha(small["source/" + m.replace(".", "/") + ".lean"])
                                     for m in roots}, "Plan source hashes")
    require(manifest["build_status"] == summary["status"] and summary["status"] in
            {GOOD, "failed", "interrupted-or-invalidated"}, "Unknown/inconsistent build status")
    require(type(summary["exit_code"]) is int, "Summary exit code")
    require(manifest["strict_results_present"] is ("run/strict-results.json" in small) and
            manifest["borrowed_inventory_present"] is ("run/strict-inherited.json" in small),
            "Manifest fresh-receipt flags")
    require("run/logs/incremental.log" in inventory, "Missing original incremental log")
    for name in inventory:
        if not name.startswith("run/"):
            continue
        suffix = name[4:]
        require(suffix in {"plan.json", "summary.json", "strict-results.json", "strict-inherited.json"} or
                suffix.startswith("strict/") or suffix in {"logs/incremental.log", "logs/fresh-driver.log"} or
                suffix in {"logs/" + m + ".log" for m in roots}, "Unknown run evidence path: " + name)
    expected = parse_scopes(small["source/" + AUDIT.replace(".", "/") + ".lean"].decode(), roots)
    return plan, summary, expected


def header_imports(source):
    """Header-only lexical loop, following project_imports in the 2b0b exporter.

    Line-comment markers have meaning only outside nested block comments.
    Stop at the first body command, so strings/proofs cannot create imports.
    """
    depth = 0
    imports = set()
    for line in source.splitlines():
        plain, position = [], 0
        while position < len(line):
            pair = line[position:position + 2]
            if pair == "/-":
                if depth == 0:
                    plain.append(" ")
                depth += 1
                position += 2
            elif pair == "-/" and depth:
                depth -= 1
                if depth == 0:
                    plain.append(" ")
                position += 2
            elif pair == "--" and depth == 0:
                break
            else:
                if depth == 0:
                    plain.append(line[position])
                position += 1
        words = "".join(plain).split()
        if not words or words in (["module"], ["prelude"]):
            continue
        if words[0] in ("public", "private"):
            words = words[1:]
        if not words or words[0] != "import":
            return imports
        words = words[1:]
        if words and words[0] == "all":
            words = words[1:]
        require(words and all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", w) for w in words),
                "Unrecognized module header import")
        imports.update(words)
    require(depth == 0, "Unterminated source header comment")
    return imports


def require_fresh_presence(small, manifest):
    require(manifest["strict_results_present"] is True and manifest["borrowed_inventory_present"] is True and
            {"run/strict-results.json", "run/strict-inherited.json"} <= set(small) and
            "run/logs/fresh-driver.log" in manifest["files"], "Missing fresh receipts/driver log")


def verify_owned_outputs(module, record, inventory):
    """Check all six exact bytes-bound companions; does not accept a root or action."""
    stem = module.replace(".", "/")
    expected = {"strict/" + stem + part for part in PARTS}
    declared = record["outputs_sha256"]
    require(isinstance(declared, dict) and set(declared) == expected, "Missing/extra fresh output companions")
    packaged = {name[4:]: info["sha256"] for name, info in inventory.items()
                if name.startswith("run/strict/" + stem + ".")}
    require(declared == packaged, "Fresh output hashes differ from actual archive")
    return declared


def verify_strict(manifest, small, plan):
    require_fresh_presence(small, manifest)
    roots, inventory = plan["roots"], manifest["files"]
    inherited, strict = decode(small["run/strict-inherited.json"]), decode(small["run/strict-results.json"])
    require(inherited["owned_roots"] == roots and inherited["inputs_stable"] is True and
            inherited["acceptance"] == "dependency-progress-only", "Unstable/inconsistent inherited inventory")
    require(strict["audits"] == [AUDIT] and
            strict["acceptance"] == "compiler-results-only-independent-audit-review-required", "Strict receipt scope")
    records = indexed(strict["records"], "module", "fresh root")
    require(set(records) == set(roots), "Missing/extra fresh root records")
    first = next(iter(records.values()))
    require(isinstance(first.get("compiler_command"), list) and len(first["compiler_command"]) == 9,
            "Malformed first fresh command")
    source_suffix = first["module"].replace(".", "/") + ".lean"
    source_path = absolute(first["compiler_command"][-1])
    require(source_path.as_posix().endswith("/" + source_suffix), "Fresh command source path")
    repo = PurePosixPath(source_path.as_posix()[:-len(source_suffix)].rstrip("/"))
    output_suffix = first["module"].replace(".", "/") + ".olean"
    output_path = absolute(first["compiler_command"][5])
    require(output_path.as_posix().endswith("/strict/" + output_suffix), "Fresh output path")
    fresh = PurePosixPath(output_path.as_posix()[:-len(output_suffix)].rstrip("/"))
    run_dir = fresh.parent
    require(run_dir.parent == repo / ".lean-ci/runs" and run_dir.name.isdigit(), "Fresh namespace location")
    abi = sha(json.dumps(manifest["identity"], sort_keys=True).encode())[:32]
    gate = repo / ".lean-ci/toolchains" / abi / "bin/lean"
    compiler = absolute(first["compiler_command"][0])
    require(compiler.name == "lean" and compiler.parent.name == "bin", "Real compiler path")
    borrowed = inherited["borrowed"]
    require(isinstance(borrowed, dict) and borrowed, "Missing inherited dependency inventory")
    stems = {m: PurePosixPath(m.replace(".", "/")) for m in roots}
    for name, binding in borrowed.items():
        target = absolute(name)
        require(target.is_relative_to(fresh), "Borrowed target outside fresh namespace")
        relative = target.relative_to(fresh)
        require(set(binding) == {"source", "sha256"} and HASH.fullmatch(binding["sha256"]) and
                absolute(binding["source"]) == repo / ".lake/build/lib/lean" / relative,
                "Borrowed source/hash binding")
        require(not any(relative.parent == stem.parent and relative.name.startswith(stem.name + ".")
                        for stem in stems.values()), "Owned cached artifact in inherited namespace")
    outputs, order = {}, {}
    for position, (module, record) in enumerate(records.items()):
        order[module] = position
        require(record["status"] == "passed" and record["exit_code"] == 0 and
                record["inputs_stable"] is True, "Failed/unstable fresh root: " + module)
        require(record["source_sha256"] == plan["source_sha256"][module] and
                record["compiler_sha256"] == EXPECTED_IDENTITY["compiler_sha256"],
                "Fresh source/compiler identity")
        log_name = f"run/logs/{module}.log"
        require(log_name in inventory and record["log_sha256"] == inventory[log_name]["sha256"], "Fresh log binding")
        stem = stems[module]
        flags = ["-DwarningAsError=true", "-j1", "-M10000", "-o",
                 str(fresh / (str(stem) + ".olean")), "-i", str(fresh / (str(stem) + ".ilean")),
                 str(repo / (str(stem) + ".lean"))]
        require(record["compiler_command"] == [str(compiler), *flags] and
                record["command"] == [str(gate), *flags], "Changed fresh compiler/gate flags")
        declared = verify_owned_outputs(module, record, inventory)
        outputs.update({str(run_dir / name): digest for name, digest in declared.items()})
    require({name for name in inventory if name.startswith("run/strict/")} ==
            {"run/" + name for record in records.values() for name in record["outputs_sha256"]},
            "Unrecorded strict output")
    own_links, borrowed_links, external_links = 0, 0, 0
    for module, record in records.items():
        inputs = record["imports_sha256"]
        require(isinstance(inputs, dict) and inputs, "Missing compiler-observed import inventory")
        found_owned = set()
        for name, digest in inputs.items():
            path = absolute(name)
            require(isinstance(digest, str) and HASH.fullmatch(digest), "Malformed imported artifact hash")
            owner = next((m for m, stem in stems.items()
                          if len(path.parts) >= len(stem.parts) and
                          path.parts[-len(stem.parts):-1] == stem.parts[:-1] and
                          path.name.startswith(stem.name + ".")), None)
            if owner is not None:
                require(name in outputs and outputs[name] == digest and order[owner] < order[module],
                        "Owned import is stale, mismatched, or not compiled earlier")
                found_owned.add(owner)
                own_links += 1
            elif path.is_relative_to(fresh):
                require(name in borrowed and digest == borrowed[name]["sha256"], "Unbound borrowed imported artifact")
                borrowed_links += 1
            else:
                external_links += 1
        source = small["source/" + module.replace(".", "/") + ".lean"].decode()
        direct_owned = header_imports(source) & set(roots)
        require(direct_owned <= found_owned, "Missing actual input for a direct owned source import")
        for owner in found_owned:
            for part in PARTS:
                name = str(fresh / (str(stems[owner]) + part))
                require(inputs.get(name) == outputs[name], "Missing/mismatched owned-import companion")
    return {"roots": len(records), "companions_per_root": sorted(PARTS),
            "owned_import_artifact_crosslinks": own_links, "borrowed_import_artifact_crosslinks": borrowed_links,
            "external_import_artifact_records": external_links, "borrowed_artifacts": len(borrowed),
            "producer_repo": str(repo), "fresh_namespace": str(fresh), "gate": str(gate),
            "compiler": str(compiler), "abi_key": abi}


def audit_rows(log, marker):
    result = []
    for line in log.splitlines():
        if marker in line:
            result.append(decode(line.split(marker, 1)[1].strip()))
    return result


def verify_audit(log, expected):
    public = indexed(audit_rows(log, "CONTINUATION_EQUATION_PUBLIC "), "name", "public audit head")
    actual = indexed(audit_rows(log, "CONTINUATION_EQUATION_AXIOMS "), "name", "actual-origin declaration")
    origins = indexed(audit_rows(log, "CONTINUATION_EQUATION_ORIGIN "), "module", "origin summary")
    summaries = audit_rows(log, "CONTINUATION_EQUATION_SUMMARY ")
    required = {name: (owner, kind) for owner, names in expected.items() for name, kind in names.items()}
    require(set(public) == set(required) and set(origins) == set(expected) and len(summaries) == 1,
            "Incomplete public/actual-origin audit coverage")
    kinds = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
    union = set()
    for name, row in actual.items():
        require(set(row) == {"name", "module", "private", "required_public", "kind", "axioms"} and
                row["module"] in expected and row["kind"] in kinds and
                type(row["private"]) is bool and type(row["required_public"]) is bool and
                row["required_public"] is (name in required), "Malformed actual-origin axiom row")
        require(isinstance(row["axioms"], list) and
                all(isinstance(a, str) for a in row["axioms"]) and
                len(row["axioms"]) == len(set(row["axioms"])) and
                set(row["axioms"]) <= STD3, "Nonstandard or duplicate recursive axiom")
        union.update(row["axioms"])
    for name, row in public.items():
        owner, kind = required[name]
        require(set(row) == {"name", "module", "kind", "level_parameters", "type_fingerprint", "type"} and
                (row["module"], row["kind"]) == (owner, kind), "Public head owner/kind mismatch")
        require(isinstance(row["type"], str) and row["type"].strip() and "⋯" not in row["type"] and
                type(row["type_fingerprint"]) is int and row["type_fingerprint"] >= 0 and
                isinstance(row["level_parameters"], list) and
                all(isinstance(level, str) for level in row["level_parameters"]), "Incomplete public type")
        require(name in actual and actual[name]["module"] == owner and actual[name]["kind"] == kind and
                actual[name]["private"] is False and actual[name]["required_public"] is True,
                "Public head missing matching actual-origin axiom row")
    for owner, row in origins.items():
        members = [r for r in actual.values() if r["module"] == owner]
        require(members and set(row) == {"module", "declarations", "private", "required_public"} and
                all(type(row[k]) is int for k in ("declarations", "private", "required_public")) and
                row["declarations"] == len(members) and
                row["private"] == sum(r["private"] for r in members) and
                row["required_public"] == len(expected[owner]) ==
                sum(r["required_public"] for r in members), "Actual-origin row count mismatch")
    summary = summaries[0]
    require(set(summary) == {"origins", "declarations", "private", "required_public", "distinct_axioms"} and
            all(type(summary[k]) is int for k in ("origins", "declarations", "private", "required_public")) and
            summary["origins"] == len(expected) and summary["declarations"] == len(actual) and
            summary["private"] == sum(r["private"] for r in actual.values()) and
            summary["required_public"] == len(required) and
            isinstance(summary["distinct_axioms"], list) and
            len(summary["distinct_axioms"]) == len(set(summary["distinct_axioms"])) and
            set(summary["distinct_axioms"]) == union, "Audit summary/count/axiom union mismatch")
    return {"summary": summary, "origins": list(origins.values()), "public_types": list(public.values()),
            "actual_origin_declarations": list(actual.values())}


def verify(args):
    directory, run, artifact, outer = acquire(args)
    manifest, small, outer_bytes = verify_archive(outer, artifact)
    bindings, ancestry = git_bindings(directory, manifest)
    plan, summary, expected = verify_bindings(manifest, small, run, args, bindings, ancestry)
    report = {
        "schema": REPORT_SCHEMA, "verifier_sha256": file_sha(__file__),
        "repository": REPOSITORY, "run_id": args.run_id, "run_attempt": args.expected_attempt,
        "expected_head": args.expected_head, "artifact_id": artifact["id"],
        "artifact_zip_sha256": file_sha(outer), "artifact_zip_bytes": outer.stat().st_size,
        "inner_archive_sha256": sha(outer_bytes["evidence.tar.gz"]),
        "source_commit": manifest["source_commit"], "checked_base": manifest["producer"]["CHECKED_BASE_SHA"],
        "producer_conclusion": run["conclusion"], "build_status": summary["status"],
        "archive_members": len(manifest["files"]), "uncompressed_bytes": manifest["uncompressed_bytes"],
        "archive_inventory_consistent": True, "independent_git_source_bindings_consistent": True,
        "source_bindings": {name[7:]: value for name, value in manifest["files"].items() if name.startswith("source/")},
        "external_metadata_sha256": {name: file_sha(directory / name) for name in
            ("run-metadata.json", "artifact-metadata.json", "git-bindings.json", "event-base-ancestry.json")},
        "expected_implementation_origins": len(expected), "expected_public_heads": sum(map(len, expected.values())),
        "fresh_evidence_consistent": False, "mathematical_acceptance": False,
        "limitations": [
            "Borrowed and external dependency binaries are absent: their recorded hashes/crosslinks are checked, not independently rehashed.",
            "The pinned compiler digest is checked against producer receipts; the compiler executable is not included in this packet.",
            "This does not independently reconstruct the entire transitive dependency source/compiler graph.",
            "Independent original-contract review and exact final-integration reconciliation remain separate requirements.",
            "Offline metadata files must be independently retrieved GitHub responses/bindings, never producer-authored substitutes.",
        ],
    }
    if summary["status"] == GOOD:
        require(run["conclusion"] == "success" and summary["exit_code"] == 0, "Producer did not succeed")
        report["strict"] = verify_strict(manifest, small, plan)
        log_name = f"run/logs/{AUDIT}.log"
        require(log_name in small, "Missing complete fresh actual-origin audit log")
        report["audit"] = verify_audit(small[log_name].decode(), expected)
        report["fresh_evidence_consistent"] = True
        report["acceptance"] = "evidence-consistency-only-independent-original-contract-review-required"
        report["status"] = "successful-original-fresh-evidence-consistent"
    else:
        require(summary["exit_code"] != 0 and run["conclusion"] != "success", "Failed producer/status disagreement")
        report["acceptance"] = "none"
        report["status"] = "failed-producer-packet-consistent-no-proof-acceptance"
        report["fresh_phase"] = ("present-but-not-accepted" if manifest["strict_results_present"] else "not-reached")
    args.output_dir.mkdir(parents=True, exist_ok=True)
    write_json(args.output_dir / "review.json", report)
    if report["fresh_evidence_consistent"]:
        final_owners = {PREFIX + name for name in ("Paper", "PaperCompact", "PaperStatement", "Retained")}
        rows = [r for r in report["audit"]["public_types"] if r["module"] in final_owners]
        transcript = "\n\n".join(f"{r['name']}\nkind: {r['kind']}\nlevels: {r['level_parameters']}\n"
                                  f"type_fingerprint: {r['type_fingerprint']}\n{r['type']}" for r in rows) + "\n"
        require(rows, "Missing final Paper/Retained type transcript")
        write_exact(args.output_dir / "paper-retained-closed-types.txt", transcript.encode())
        print(transcript)
    print(json.dumps({key: report[key] for key in ("status", "acceptance", "mathematical_acceptance",
        "fresh_evidence_consistent", "run_id", "run_attempt", "artifact_id", "source_commit", "build_status")}, sort_keys=True))
    return 0 if report["fresh_evidence_consistent"] or not args.require_success else 3


def self_test():
    """Exercise corruption rejection; synthetic cases confer no proof credit."""
    passed = []
    header = """module
/-- A doc comment with -- a line marker and an actual closing delimiter. -/
/- Outer -- ignored inside block
   /- Nested -/
-/
public import all JainFirst.NativeInterface.V2.StripSpaces /- close after --/
import Lean -- import JainFirst.Hidden
def body := "do not scan /- strings"
import JainFirst.NotAHeader
"""
    require(header_imports(header) == {"JainFirst.NativeInterface.V2.StripSpaces", "Lean"},
            "Header comment lexical fixture")
    passed.append("header-nested-block-doc-and-line-comments")
    def rejects(label, callback, needle):
        try:
            callback()
        except ValueError as error:
            require(needle in str(error), "Wrong rejection for " + label + ": " + str(error))
            passed.append(label)
            return
        raise ValueError("Corruption accepted: " + label)
    def fixture(directory, corrupt=False, extra=False):
        payload = b"original\n"
        manifest = {"schema": MANIFEST_SCHEMA, "uncompressed_bytes": len(payload),
                    "files": {"run/plan.json": {"bytes": len(payload), "sha256": sha(payload)}}}
        mb = (json.dumps(manifest, sort_keys=True) + "\n").encode()
        tb = io.BytesIO()
        with tarfile.open(fileobj=tb, mode="w:gz") as archive:
            files = [("manifest.json", mb), ("run/plan.json", b"modified\n" if corrupt else payload)]
            if extra:
                files.append(("run/extra.json", b"x"))
            for name, data in files:
                info = tarfile.TarInfo(name)
                info.size = len(data)
                archive.addfile(info, io.BytesIO(data))
        content = tb.getvalue()
        outer = directory / ("bad-hash.zip" if corrupt else "bad-inventory.zip" if extra else "valid.zip")
        with zipfile.ZipFile(outer, "w") as archive:
            for name, data in (("manifest.json", mb), ("evidence.tar.gz", content),
                               ("evidence.sha256", (sha(content) + "  evidence.tar.gz\n").encode())):
                archive.writestr(name, data)
        return outer, {"size_in_bytes": outer.stat().st_size, "digest": "sha256:" + file_sha(outer)}
    with tempfile.TemporaryDirectory(prefix="verify-830f-test-") as name:
        directory = Path(name)
        good = fixture(directory)
        verify_archive(*good)
        rejects("member-hash-corruption-with-valid-outer-digest",
                lambda: verify_archive(*fixture(directory, corrupt=True)), "Tar member hash")
        rejects("extra-inner-inventory-member",
                lambda: verify_archive(*fixture(directory, extra=True)), "tar member")
        wrong = dict(good[1], digest="sha256:" + "0" * 64)
        rejects("incorrect-provider-zip-digest", lambda: verify_archive(good[0], wrong), "provider digest")
    rejects("claimed-success-without-fresh-receipts",
            lambda: require_fresh_presence({}, {"strict_results_present": False,
                "borrowed_inventory_present": False, "files": {}}), "Missing fresh receipts")
    fields = {
        "PUBLIC": {"name": "a", "module": "O", "kind": "theorem", "level_parameters": [],
                   "type_fingerprint": 1, "type": "True"},
        "AXIOMS": {"name": "a", "module": "O", "kind": "theorem", "private": False,
                   "required_public": True, "axioms": ["sorryAx"]},
        "ORIGIN": {"module": "O", "declarations": 1, "private": 0, "required_public": 1},
        "SUMMARY": {"origins": 1, "declarations": 1, "private": 0, "required_public": 1,
                    "distinct_axioms": ["sorryAx"]},
    }
    log = "\n".join("CONTINUATION_EQUATION_" + tag + " " + json.dumps(row) for tag, row in fields.items())
    rejects("forbidden-recursive-axiom", lambda: verify_audit(log, {"O": {"a": "theorem"}}),
            "Nonstandard or duplicate recursive axiom")
    print(json.dumps({"self_tests": passed, "proof_acceptance": False}, sort_keys=True))
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-id", type=int)
    parser.add_argument("--expected-head")
    parser.add_argument("--expected-attempt", type=int, default=1)
    parser.add_argument("--expected-artifact-id", type=int)
    parser.add_argument("--output-dir", type=Path)
    parser.add_argument("--evidence-dir", type=Path,
                        help="Directory holding original evidence.zip and independent metadata JSON files")
    parser.add_argument("--require-success", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    parser.error("Provide --run-id, --expected-head, and --output-dir") if (
        args.run_id is None or args.expected_head is None or args.output_dir is None) else None
    require(args.run_id > 0 and args.expected_attempt > 0 and COMMIT.fullmatch(args.expected_head),
            "Invalid expected immutable run/head/attempt")
    return verify(args)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, OSError, zipfile.BadZipFile, tarfile.TarError) as error:
        print(json.dumps({"status": "verification-rejected", "acceptance": "none",
                          "mathematical_acceptance": False, "error": str(error)}), file=sys.stderr)
        sys.exit(2)
