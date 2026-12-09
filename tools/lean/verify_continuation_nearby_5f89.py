#!/usr/bin/env python3
"""Verify the original, bounded GitHub evidence ZIP for the nearby-coordinate lane.

Provider and run JSON must be fetched independently from GitHub.  This receiver
does not download, rewrite, repair, normalize, or reconstruct evidence.  It
checks the supplied original archive, exact Git sources, strict receipts,
preserved original dependency receipts/logs, and exhaustive audit output.
Borrowed dependency bodies are absent by design; their receipts are crosslinked,
not described as a second local compilation or a rehash of omitted bodies.
"""
from __future__ import annotations

import argparse
import contextlib
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tarfile
import tempfile
import zipfile


REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-nearby-coordinates-20261209-5f89"
WORKFLOW = ".github/workflows/continuation-nearby-check-5f89.yml"
PROBE_WORKFLOW = ".github/workflows/continuation-nearby-probe-5f89.yml"
INVERSE_PROBE_WORKFLOW = ".github/workflows/continuation-nearby-inverse-probe-5f89.yml"
SPEC = "ci/lean/contributions/continuation-nearby-coordinates-20261209-5f89.json"
HELPER = "tools/lean/continuation_nearby_check_5f89.py"
BOOTSTRAP = "tools/lean/continuation_nearby_bootstrap_5f89.py"
PREFIX = "JainFirst.Unconditional.ContinuationNearbyCoordinates."
OWNERS = {PREFIX + name for name in (
    "Compact", "CompactFamily", "Consumer", "CoordinateJets", "EndChords",
    "JetDifference", "JetEndpointContract", "JetMovingEnds", "JetNativeEndJets",
    "JetPreglue", "JetSelectedEnds", "Main", "Moving", "MovingFamily",
    "MovingGeometry", "Paper", "UniformFrames", "UniformInverse")}
AUDIT = PREFIX + "Audit"
ROOTS = OWNERS | {AUDIT}
ACTION = "continuation-maps--breaking-nearby-coordinates"
GOOD = "strict-roots-passed-review-required"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
STD3 = {"propext", "Classical.choice", "Quot.sound"}
HOST_ROOT = "/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean"
STATE = HOST_ROOT + "/.lean-ci-nearby-5f89"
REAL_COMPILER = "/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
COMPILER_HASH = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
COMPILER_VERSION = ("Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit "
                    "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)")
LAKE_VERSION = "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)"
OLD_ARTIFACT = 16065025729
OLD_RUN = 47827148250
OLD_HEAD = "bf30ba2383dc7f624148f861c7e22d18ffd1a4ff"
OLD_ZIP_HASH = "190c9110ada76e7eb65814b6071170aa9acea31cfe1240bcca93e360d14fc0e8"
OLD_ZIP_BYTES = 1041862870
OLD_GZIP_HASH = "eab7d7cfbd5ee00167f12ae1adc256fec72d45fade52610d93d97c5467399fef"
OLD_INVENTORY_HASH = "5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216"
OLD_ROOT = "/workspace/scratch/33b22a72589c/unit-vector-flows-lean"
MAX_ZIP = 512 * 1024**2
MAX_GZIP = 384 * 1024**2
MAX_FILES_BYTES = 512 * 1024**2
MAX_TAR = 544 * 1024**2
MAX_JSON = 96 * 1024**2
MAX_FILES = 12000
MAX_MODULES = 4096
HASH = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
RUN_PATH = re.compile(re.escape(STATE) + r"/runs/[0-9]{10,30}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(data):
    require(len(data) <= MAX_JSON, "Oversize JSON document")
    return json.loads(data, object_pairs_hook=no_duplicates,
                      parse_constant=lambda value: (_ for _ in ()).throw(
                          ValueError("Non-finite JSON number: " + value)))


def read_json(path, limit=MAX_JSON):
    path = Path(path)
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= limit,
            "Missing, linked or oversize JSON: " + str(path))
    return decode(path.read_bytes())


def safe_name(name):
    require(isinstance(name, str) and name and "\x00" not in name and "\\" not in name,
            "Invalid archive/path name")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts
            and path.as_posix() == name and name != ".", "Noncanonical relative path: " + name)
    return name


def absolute_name(name):
    require(isinstance(name, str) and name.startswith("/") and "\x00" not in name
            and "\\" not in name and ".." not in PurePosixPath(name).parts
            and PurePosixPath(name).as_posix() == name, "Noncanonical absolute path: " + str(name))
    return name


def integer(value, label, minimum=0):
    require(type(value) is int and value >= minimum, "Invalid " + label)
    return value


def hashes(value, label):
    require(isinstance(value, dict), "Missing hash map: " + label)
    for name, digest in value.items():
        require(isinstance(name, str) and isinstance(digest, str) and HASH.fullmatch(digest),
                "Malformed hash binding: " + label)
    return value


def indexed(rows, key, label):
    require(isinstance(rows, list), "Expected row list: " + label)
    result = {}
    for row in rows:
        require(isinstance(row, dict) and isinstance(row.get(key), str), "Malformed " + label)
        require(row[key] not in result, "Duplicate " + label + ": " + row[key])
        result[row[key]] = row
    return result


def module_path(module):
    require(isinstance(module, str) and MODULE.fullmatch(module), "Invalid project module")
    return module.replace(".", "/")


def source_name(module):
    return "source/" + module_path(module) + ".lean"


def expected_identity(configuration):
    return {"schema": "jain-lean-checkpoint-v1", "platform": "Linux", "architecture": "x86_64",
            "compiler_version": COMPILER_VERSION, "compiler_sha256": COMPILER_HASH,
            "lake_version": LAKE_VERSION, "configuration": configuration}


def verify_provider(archive, provider, run, artifact_id, run_id, attempt, head):
    require(COMMIT.fullmatch(head), "Expected source must be a full Git commit")
    for value, label in ((artifact_id, "artifact id"), (run_id, "run id"), (attempt, "run attempt")):
        integer(value, label, 1)
    require(provider["id"] == artifact_id and provider["expired"] is False
            and provider["name"] == f"continuation-nearby-check-5f89-{run_id}-{attempt}",
            "Artifact identity/name/expiry differs")
    execution = provider["workflow_run"]
    require(execution["id"] == run_id and execution["head_sha"] == head
            and execution["head_branch"] == BRANCH, "Artifact producer binding differs")
    require(run["id"] == run_id and run["run_attempt"] == attempt
            and run["head_sha"] == head and run["head_branch"] == BRANCH
            and run["repository"]["full_name"] == REPOSITORY
            and run["path"] == WORKFLOW and run["event"] == "push"
            and run["status"] == "completed" and run["conclusion"] == "success",
            "Independent GitHub run is not the expected successful producer")
    if "head_repository" in run:
        require(run["head_repository"]["full_name"] == REPOSITORY, "Unexpected head repository")
    size = integer(provider["size_in_bytes"], "provider byte count", 1)
    require(size < MAX_ZIP and archive.is_file() and not archive.is_symlink()
            and archive.stat().st_size == size, "Original ZIP size/type differs")
    digest = file_hash(archive)
    require(provider["digest"] == "sha256:" + digest, "Original ZIP differs from provider SHA-256")
    return digest


def read_exact(stream, size):
    result = bytearray()
    while len(result) < size:
        block = stream.read(min(size - len(result), 1024 * 1024))
        require(block, "Truncated byte stream")
        result.extend(block)
    return bytes(result)


def receive_archive(archive, directory):
    """Stream original members into a temporary verification area; never extract links."""
    with zipfile.ZipFile(archive) as outer:
        entries = outer.infolist()
        require(len(entries) == 3 and {entry.filename for entry in entries}
                == {"manifest.json", "evidence.tar.gz", "evidence.sha256"}, "Original ZIP inventory differs")
        for entry in entries:
            safe_name(entry.filename)
            mode = entry.external_attr >> 16
            require(not entry.is_dir() and stat.S_IFMT(mode) in (0, stat.S_IFREG)
                    and entry.flag_bits & 1 == 0
                    and entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "Nonregular/encrypted/unsupported ZIP entry")
            limit = MAX_GZIP if entry.filename == "evidence.tar.gz" else MAX_JSON
            require(0 <= entry.file_size < limit, "Oversize ZIP member")
        manifest_raw = outer.read("manifest.json")
        manifest = decode(manifest_raw)
        inventory = manifest["files"]
        require(isinstance(inventory, dict) and 0 < len(inventory) < MAX_FILES, "Evidence inventory count")
        total = 0
        for name, info in inventory.items():
            safe_name(name)
            require(name.startswith(("source/", "run/", "provenance/"))
                    and isinstance(info, dict) and set(info) == {"sha256", "bytes"}
                    and HASH.fullmatch(info["sha256"]), "Invalid evidence inventory item: " + name)
            total += integer(info["bytes"], "inventory byte count")
        require(total < MAX_FILES_BYTES, "Evidence inventory exceeds its uncompressed bound")
        compressed = directory / "original-evidence.tar.gz"
        with outer.open("evidence.tar.gz") as incoming, compressed.open("xb") as output:
            while block := incoming.read(1024 * 1024):
                output.write(block)
        gzip_hash = file_hash(compressed)
        require(outer.read("evidence.sha256") == (gzip_hash + "  evidence.tar.gz\n").encode(),
                "Original inner archive checksum differs")
    # A bounded seekable tar also permits checking padding/trailing data instead
    # of silently accepting a second archive after the first end marker.
    tar_path = directory / "verified-evidence.tar"
    uncompressed = 0
    with gzip.open(compressed, "rb") as incoming, tar_path.open("xb") as output:
        while block := incoming.read(1024 * 1024):
            uncompressed += len(block)
            require(uncompressed <= MAX_TAR, "Decompressed tar exceeds its bound")
            output.write(block)
    compressed.unlink()
    require(uncompressed % 512 == 0, "Non-block-aligned tar")
    extracted = directory / "members"
    extracted.mkdir()
    seen = set()
    with tarfile.open(tar_path, "r:") as tar:
        for entry in tar:
            name = safe_name(entry.name)
            require(entry.isfile() and entry.type in (tarfile.REGTYPE, tarfile.AREGTYPE)
                    and not entry.sparse and not entry.linkname,
                    "Nonregular/link/sparse tar member: " + name)
            require(name not in seen and len(seen) < MAX_FILES, "Duplicate/excess tar member: " + name)
            require(set(entry.pax_headers) <= {"path", "mtime"}, "Unexpected tar extended header")
            seen.add(name)
            require(name == "manifest.json" or name in inventory, "Uninventoried tar member: " + name)
            expected = ({"sha256": sha(manifest_raw), "bytes": len(manifest_raw)}
                        if name == "manifest.json" else inventory[name])
            require(entry.size == expected["bytes"], "Tar/inventory byte count: " + name)
            # Hash every byte, including compiled companions.  Only metadata,
            # sources and complete logs need a temporary filesystem copy.
            keep = name == "manifest.json" or name.startswith("source/") or name.endswith((".json", ".log"))
            target = extracted / name if keep else None
            if target is not None:
                target.parent.mkdir(parents=True, exist_ok=True)
            digest = hashlib.sha256()
            with tar.extractfile(entry) as incoming, (target.open("xb") if target is not None else contextlib.nullcontext()) as output:
                while block := incoming.read(1024 * 1024):
                    digest.update(block)
                    if output is not None:
                        output.write(block)
            require(digest.hexdigest() == expected["sha256"], "Tar member checksum differs: " + name)
        end = tar.offset
    require(seen == set(inventory) | {"manifest.json"}, "Incomplete original tar inventory")
    with tar_path.open("rb") as stream:
        stream.seek(end)
        padding = 0
        while block := stream.read(1024 * 1024):
            require(not any(block), "Nonzero data after tar end")
            padding += len(block)
        require(padding >= 1024, "Missing tar end blocks")
    require((extracted / "manifest.json").read_bytes() == manifest_raw,
            "Embedded and outer manifests differ")
    # The original ZIP remains untouched; transient decompression is discarded.
    tar_path.unlink()
    return manifest, extracted, gzip_hash


class GitSources:
    """Hash exact commit blobs in one bounded git-cat-file session."""
    def __init__(self, repo, commit):
        self.repo, self.commit, self.cache = repo, commit, {}
        require(COMMIT.fullmatch(commit), "Invalid Git source commit")
        kind = subprocess.check_output(["git", "cat-file", "-t", commit], cwd=repo).strip()
        require(kind == b"commit", "Source object is not a Git commit")
        tree = subprocess.check_output(["git", "ls-tree", "-r", "-z", commit], cwd=repo)
        self.tree = {}
        for item in tree.split(b"\x00"):
            if not item:
                continue
            description, name = item.split(b"\t", 1)
            self.tree[name.decode()] = description.decode().split()
        self.process = subprocess.Popen(["git", "cat-file", "--batch"], cwd=repo,
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def read(self, name):
        safe_name(name)
        if name not in self.cache:
            entry = self.tree.get(name)
            require(entry and entry[0] in {"100644", "100755"} and entry[1] == "blob",
                    "Git source is not an ordinary tracked file: " + name)
            self.process.stdin.write((self.commit + ":" + name + "\n").encode())
            self.process.stdin.flush()
            header = self.process.stdout.readline().decode().strip().split()
            require(len(header) == 3 and header[0] == entry[2] and header[1] == "blob",
                    "Missing/wrong Git source blob: " + name)
            size = int(header[2])
            require(0 <= size <= 8 * 1024**2, "Oversize Git source blob: " + name)
            data = read_exact(self.process.stdout, size)
            require(self.process.stdout.read(1) == b"\n", "Invalid git-cat-file frame")
            self.cache[name] = (sha(data), data)
        return self.cache[name][1]

    def digest(self, name):
        self.read(name)
        return self.cache[name][0]

    def close(self):
        self.process.stdin.close()
        self.process.stdout.close()
        require(self.process.wait(timeout=10) == 0, "git-cat-file failed")


def lean_imports(data):
    """Read only the Lean module/import header, with nested comments removed."""
    text = data.decode("utf-8")
    cleaned, depth, pos = [], 0, 0
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            pos += 2
        elif depth and text.startswith("-/", pos):
            depth -= 1
            pos += 2
        elif not depth and text.startswith("--", pos):
            pos = text.find("\n", pos)
            if pos < 0:
                break
        else:
            if not depth or text[pos] == "\n":
                cleaned.append(text[pos])
            pos += 1
    require(depth == 0, "Unclosed Lean source comment")
    result = []
    for line in "".join(cleaned).splitlines():
        line = line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        match = re.fullmatch(r"(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.' ]+)", line)
        if not match:
            break
        result.extend(match[1].split())
    return result


def audit_scope(data):
    text = data.decode("utf-8")
    start = text.index("let scopes : Array (Name × Array (Name × String)) := #[")
    finish = text.index("unless scopes.size == 18 do", start)
    body = text[start:finish].split(":= #[", 1)[1].strip()
    scopes, heads = {}, {}
    block = re.compile(r"\(\x60([A-Za-z0-9_.]+),\s*#\[(.*?)\]\)", re.S)
    cursor = 0
    for match in block.finditer(body):
        require(not body[cursor:match.start()].strip(" \n\t,"), "Unexpected Audit scope syntax")
        owner = match[1]
        require(owner in OWNERS and owner not in scopes, "Repeated/foreign audit owner")
        rows = list(re.finditer(r'\(\x60([A-Za-z0-9_.]+),\s*"(theorem|definition)"\)', match[2]))
        tail = 0
        scopes[owner] = []
        for row in rows:
            require(not match[2][tail:row.start()].strip(" \n\t,"), "Unexpected required-head syntax")
            name, kind = row.groups()
            require(name.startswith(PREFIX) and name not in heads, "Repeated/foreign public head")
            heads[name] = (owner, kind)
            scopes[owner].append(name)
            tail = row.end()
        require(not match[2][tail:].strip(" \n\t,"), "Trailing required-head syntax")
        cursor = match.end()
    require(body[cursor:].strip() == "]" and set(scopes) == OWNERS and len(heads) == 41,
            "Audit source must specify exactly 18 origins and 41 public heads")
    require(set(lean_imports(data)) & ROOTS == OWNERS, "Audit direct import scope differs")
    return scopes, heads


def verify_audit(data, source):
    scopes, heads = audit_scope(source)
    parsed = {"AXIOMS": [], "ORIGIN": [], "SUMMARY": []}
    marker = "CONTINUATION_NEARBY_COORDINATES_"
    for line in data.decode("utf-8").splitlines():
        if marker not in line:
            continue
        require(line.count(marker) == 1, "Repeated audit marker on one line")
        suffix = line.split(marker, 1)[1]
        kind, separator, raw = suffix.partition(" ")
        require(separator and kind in parsed, "Unknown/malformed audit row marker")
        parsed[kind].append(decode(raw))
    declarations = indexed(parsed["AXIOMS"], "name", "actual-origin declaration")
    origins = indexed(parsed["ORIGIN"], "module", "audit origin")
    require(set(origins) == OWNERS and len(parsed["SUMMARY"]) == 1, "Missing/extra audit origin or summary")
    require(0 < len(declarations) < 100000, "Unbounded/empty actual-origin declaration inventory")
    seen_heads, observed = set(), set()
    for name, row in declarations.items():
        require(set(row) == {"name", "module", "private", "required_public", "kind", "axioms"},
                "Audit declaration schema differs")
        require(row["module"] in OWNERS and type(row["private"]) is bool
                and type(row["required_public"]) is bool, "Invalid audit declaration origin/flags")
        require(row["private"] == name.startswith("_private."), "Private declaration flag differs")
        require(row["kind"] in {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"},
                "Unexpected declaration kind/owned axiom")
        require(isinstance(row["axioms"], list) and all(isinstance(a, str) for a in row["axioms"])
                and len(row["axioms"]) == len(set(row["axioms"])) and set(row["axioms"]) <= STD3,
                "Unexpected/duplicate recursive axiom: " + name)
        observed.update(row["axioms"])
        require(row["required_public"] == (name in heads), "Required-public flag differs: " + name)
        if name in heads:
            require((row["module"], row["kind"]) == heads[name] and not row["private"],
                    "Required public head has wrong owner/kind/visibility: " + name)
            seen_heads.add(name)
    require(seen_heads == set(heads), "Missing required public head")
    for owner, origin in origins.items():
        entries = [row for row in declarations.values() if row["module"] == owner]
        require(set(origin) == {"module", "declarations", "private", "required_public"}, "Origin row schema")
        for field in ("declarations", "private", "required_public"):
            integer(origin[field], "origin " + field)
        require(entries and origin["declarations"] == len(entries)
                and origin["private"] == sum(row["private"] for row in entries)
                and origin["required_public"] == len(scopes[owner]), "Origin inventory/count differs: " + owner)
    total = parsed["SUMMARY"][0]
    require(set(total) == {"origins", "declarations", "private", "required_public", "distinct_axioms"},
            "Audit summary schema")
    for field in ("origins", "declarations", "private", "required_public"):
        integer(total[field], "summary " + field)
    require(total["origins"] == 18 and total["required_public"] == 41
            and total["declarations"] == len(declarations)
            and total["private"] == sum(row["private"] for row in declarations.values())
            and isinstance(total["distinct_axioms"], list)
            and len(total["distinct_axioms"]) == len(set(total["distinct_axioms"]))
            and set(total["distinct_axioms"]) == observed, "Audit totals/axiom union differ")
    return {"origins": 18, "required_public_heads": 41, "declarations": len(declarations),
            "private_declarations": total["private"], "recursive_axioms": sorted(observed)}


def verify_sources(manifest, directory, git, head):
    inventory = manifest["files"]
    required = {source_name(module) for module in ROOTS} | {
        "source/" + name for name in (*CONFIGS, SPEC, WORKFLOW, PROBE_WORKFLOW, INVERSE_PROBE_WORKFLOW, HELPER, BOOTSTRAP,
                                      "tools/lean/ci.py", "tools/lean/lean_gate.py")}
    actual = {name for name in inventory if name.startswith("source/")}
    require(actual == required, "Packaged source/configuration/gate scope differs")
    for name in actual:
        require(inventory[name]["sha256"] == git.digest(name[7:])
                and (directory / name).read_bytes() == git.read(name[7:]),
                "Packaged source differs from exact Git commit: " + name)
    configuration = {name: git.digest(name) for name in CONFIGS}
    identity = expected_identity(configuration)
    require(manifest["identity"] == identity, "Pinned compiler/platform/configuration identity differs")
    spec = read_json(directory / ("source/" + SPEC))
    require(spec == {"action": ACTION, "roots": sorted(OWNERS), "audits": [AUDIT]},
            "Contribution does not specify the exact 18 implementation roots and audit")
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


def verify_plan(manifest, directory, git, head, identity):
    plan = read_json(directory / "run/plan.json")
    summary = read_json(directory / "run/summary.json")
    require(plan["schema"] == summary["schema"] == "jain-lean-checkpoint-v1"
            and plan["source_commit"] == summary["source_commit"] == head
            and summary["plan"] == plan and summary["identity"] == identity,
            "Plan/summary/source identity differs")
    require(plan["action"] == ACTION and plan["roots"] == sorted(ROOTS)
            and plan["audits"] == [AUDIT] and plan["whole_project"] is False,
            "Plan is not exactly the original action and 19 strict roots")
    require(manifest["build_status"] == summary["status"] == GOOD
            and type(summary["exit_code"]) is int and summary["exit_code"] == 0
            and summary["acceptance"] == "none"
            and summary["dependency_method"] == "original-receipt-qualified-legacy-checkpoint"
            and "failure" not in summary, "Final strict build failed, was incomplete or changed contract")
    require(summary.get("diagnostic_only", False) is False, "Diagnostic summaries cannot close this action")
    require(hashes(plan["source_sha256"], "owned plan sources") == {
        module: git.digest(module_path(module) + ".lean") for module in ROOTS}, "Owned planned sources differ")
    base = plan["comparison_base"]
    require(isinstance(base, str) and COMMIT.fullmatch(base) and plan["base"] == base, "Plan base identity differs")
    result = subprocess.run(["git", "merge-base", "--is-ancestor", base, head], cwd=git.repo)
    require(result.returncode == 0, "Planned base is not an ancestor of the checked source")
    old = GitSources(git.repo, base)
    try:
        for name in (*CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py"):
            require(old.read(name) == git.read(name), "Common strict gate/config changed from recorded base: " + name)
    finally:
        old.close()
    changed = subprocess.check_output(["git", "diff", "--no-renames", "--name-only", base, head, "--"],
                                      cwd=git.repo).decode().splitlines()
    require(plan["changed_paths"] == changed, "Planned changed paths differ from exact Git commits")
    return plan, summary


def artifact_outputs(module, values, prefix):
    hashes(values, "outputs of " + module)
    stem = prefix + module_path(module)
    require(set(values) == {stem + suffix for suffix in SUFFIXES},
            "Not exactly six artifact companions: " + module)
    return values


def preserved_evidence(directory, inventory, module, qualification):
    evidence = qualification["preserved_original_evidence"]
    require(isinstance(evidence, dict) and set(evidence) == {"receipt", "log"},
            "Missing preserved original receipt/log: " + module)
    result = {}
    for kind, filename in (("receipt", "original-receipt.json"), ("log", "compiler.log")):
        entry = evidence[kind]
        name = f"provenance/qualified-originals/{module}/{filename}"
        require(set(entry) == {"path", "sha256", "bytes"} and entry["path"] == name
                and inventory.get(name) == {"sha256": entry["sha256"], "bytes": entry["bytes"]}
                and entry["sha256"] == qualification["original_" + kind + "_sha256"],
                "Preserved original evidence is not byte-bound to qualification: " + module)
        result[kind] = directory / name
    return result


def verify_legacy_provider(directory, closure):
    inventory_path = directory / "provenance/original-inventory.json"
    require(file_hash(inventory_path) == OLD_INVENTORY_HASH, "Original historical inventory bytes differ")
    old = read_json(inventory_path)
    provider = read_json(directory / "provenance/artifact-provider.json")
    run = read_json(directory / "provenance/producer-run.json")
    require(provider["id"] == OLD_ARTIFACT and provider["expired"] is False
            and provider["size_in_bytes"] == OLD_ZIP_BYTES and provider["digest"] == "sha256:" + OLD_ZIP_HASH
            and provider["workflow_run"]["id"] == OLD_RUN
            and provider["workflow_run"]["head_sha"] == OLD_HEAD, "Historical provider pin differs")
    require(run["id"] == OLD_RUN and run["run_attempt"] == 1 and run["head_sha"] == OLD_HEAD
            and run["conclusion"] == "success" and run["repository"]["full_name"] == REPOSITORY
            and run["path"] == ".github/workflows/endpoint-caps-validation.yml", "Historical run pin differs")
    require(old["repository"] == REPOSITORY and old["producer_marker"]["compiler_sha256"] == COMPILER_HASH,
            "Historical inventory compiler/repository differs")
    extraction = read_json(directory / "provenance/extraction.json")
    selected = (set(closure["imports"]) - ROOTS) & set(old["accepted_modules"])
    files = set()
    for module in selected:
        stem = "unit-vector-flows-lean/.lake/build/lib/lean/" + module_path(module)
        files.update(stem + suffix for suffix in SUFFIXES)
        files.update({old["accepted_modules"][module]["receipt"], "build/logs/" + module + ".log"})
    require(extraction["archive_sha256"] == OLD_ZIP_HASH and extraction["inner_sha256"] == OLD_GZIP_HASH
            and extraction["inventory_sha256"] == OLD_INVENTORY_HASH
            and extraction["verified_archive_files"] == len(old["files"]) + 1
            and extraction["selected_modules"] == sorted(selected)
            and extraction["selected_files"] == len(files)
            and extraction["selected_bytes"] == sum(old["files"][name]["bytes"] for name in files)
            and extraction["acceptance"] == "dependency-candidates-only-source-and-import-qualification-still-required",
            "Historical extraction receipt differs from the original pinned inventory")
    return old


def original_to_host(values):
    """Check the one pinned original checkout prefix; do not normalize receipt paths."""
    hashes(values, "original raw input/output map")
    result = {}
    for name, digest in values.items():
        absolute_name(name)
        require(name.startswith(OLD_ROOT + "/"), "Unexpected original raw checkout prefix")
        suffix = safe_name(name[len(OLD_ROOT) + 1:])
        result[HOST_ROOT + "/" + suffix] = digest
    require(len(result) == len(values), "Original path mapping was not injective")
    return result


def fresh_record(record, module, log_hash, abi):
    require(record["module"] == module and type(record["exit_code"]) is int and record["exit_code"] == 0
            and record["inputs_stable"] is True and record["warningAsError"] is True
            and record["compiler_sha256"] == COMPILER_HASH and record["log_sha256"] == log_hash
            and record["acceptance"] == "fresh-dependency-compiler-progress-only", "Invalid raw fresh dependency receipt: " + module)
    stem = HOST_ROOT + "/.lake/build/lib/lean/" + module_path(module)
    require(record["command"] == [STATE + "/toolchains/" + abi + "/bin/lean", "-j1", "-M10000",
        "-DwarningAsError=true", "-o", stem + ".olean", "-i", stem + ".ilean",
        HOST_ROOT + "/" + module_path(module) + ".lean"], "Fresh dependency invocation differs: " + module)
    artifact_outputs(module, record["outputs_sha256"], HOST_ROOT + "/.lake/build/lib/lean/")
    return hashes(record["inputs_sha256"], "fresh dependency inputs")


def verify_dependencies(manifest, directory, closure, identity):
    old = verify_legacy_provider(directory, closure)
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
            root = HOST_ROOT + "/.lean-nearby-dependency-progress-5f89/" + module
            require(qualification["original_receipt"] == root + "/original-receipt.json"
                    and qualification["original_log"] == root + "/compiler.log"
                    and raw["schema"] == "nearby-original-fresh-dependency-progress-v1"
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


def verify_inputs(values, module, closure, identity, project_outputs, shared, packages, *, strict_prefix=None):
    hashes(values, "actual compiler inputs of " + module)
    require(values, "Empty compiler input inventory: " + module)
    source_hashes = closure["source_sha256"]
    configuration = identity["configuration"]
    for name, digest in values.items():
        absolute_name(name)
        require(name not in shared or shared[name] == digest, "Conflicting compiler input hash: " + name)
        shared[name] = digest
        if name in project_outputs:
            require(digest == project_outputs[name], "Imported project artifact changed: " + name)
        elif strict_prefix and name.startswith(strict_prefix + "/"):
            raise ValueError("Unbound imported strict artifact: " + name)
        elif name.startswith(HOST_ROOT + "/JainFirst"):
            relative = name[len(HOST_ROOT) + 1:]
            require(relative.endswith(".lean"), "Unexpected project input path")
            dependency = relative[:-5].replace("/", ".")
            require(source_hashes.get(dependency) == digest, "Project source input differs: " + name)
        elif name.startswith(HOST_ROOT + "/.lake/build/"):
            raise ValueError("Unbound or stale project build artifact: " + name)
        elif name in {HOST_ROOT + "/" + item for item in CONFIGS}:
            require(configuration[name[len(HOST_ROOT) + 1:]] == digest, "Configuration input differs")
        elif name.startswith(HOST_ROOT + "/.lake/packages/"):
            relative = name[len(HOST_ROOT + "/.lake/packages/"):]
            require(relative.split("/", 1)[0] in packages and "/" in relative, "Unpinned package input: " + name)
        else:
            require(name.startswith(REAL_COMPILER.removesuffix("/bin/lean") + "/lib/lean/"),
                    "Compiler input outside the fixed checkout/toolchain: " + name)
    if strict_prefix is None:
        required_sources = {module, *(item for item in closure["imports"][module] if item.startswith("JainFirst."))}
        for dependency in required_sources:
            require(values.get(HOST_ROOT + "/" + module_path(dependency) + ".lean") == source_hashes[dependency],
                    "Dependency receipt omits original source: " + module + " <- " + dependency)
        for name, digest in configuration.items():
            require(values.get(HOST_ROOT + "/" + name) == digest, "Dependency receipt omits configuration")
    for dependency in closure["imports"][module]:
        if dependency.startswith("JainFirst."):
            prefix = strict_prefix + "/" if strict_prefix else HOST_ROOT + "/.lake/build/lib/lean/"
            stem = prefix + module_path(dependency)
            for suffix in SUFFIXES:
                require(stem + suffix in project_outputs and values.get(stem + suffix) == project_outputs[stem + suffix],
                        "Direct project import lacks a bound companion: " + module + " <- " + dependency)
        else:
            ending = "/" + dependency.replace(".", "/") + ".olean"
            require(any(name.endswith(ending) for name in values), "Direct external import omitted: " + module + " <- " + dependency)


def verify_strict(manifest, directory, plan, identity, closure, dependency_outputs):
    strict = read_json(directory / "run/strict-results.json")
    inherited = read_json(directory / "run/strict-inherited.json")
    require(strict["audits"] == [AUDIT] and strict["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Strict receipt audit scope/acceptance differs")
    records = indexed(strict["records"], "module", "strict root")
    require(set(records) == ROOTS and len(records) == 19, "Not exactly 19 fresh owned strict records")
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
    require(len(owned_names) == 114 and owned_names == {name for name in manifest["files"] if name.startswith("run/strict/")},
            "Owned archive output inventory differs from exactly 19 times six artifacts")
    return records, outputs, prefix, len(borrowed)


def verify_bundle(manifest, directory, repo, head, run_id, attempt):
    require(manifest["schema"] == "continuation-nearby-scoped-evidence-5f89/v1"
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
        plan, _ = verify_plan(manifest, directory, git, head, identity)
        dependency_outputs, dependency_inputs, kinds = verify_dependencies(manifest, directory, closure, identity)
        records, strict_outputs, prefix, borrowed_count = verify_strict(
            manifest, directory, plan, identity, closure, dependency_outputs)
        packages = {entry["name"] for entry in decode(git.read("lake-manifest.json"))["packages"]}
        shared = {}
        for module, inputs in dependency_inputs.items():
            require(not (set(closure["imports"][module]) & ROOTS), "Nonowned dependency requires an unbuilt owned root")
            verify_inputs(inputs, module, closure, identity, dependency_outputs, shared, packages)
        for module, record in records.items():
            verify_inputs(record["imports_sha256"], module, closure, identity, strict_outputs,
                          shared, packages, strict_prefix=prefix)
        audit = verify_audit((directory / ("run/logs/" + AUDIT + ".log")).read_bytes(),
                             git.read(module_path(AUDIT) + ".lean"))
        return {"source_commit": head, "run_id": run_id, "run_attempt": attempt, "compiler_sha256": COMPILER_HASH,
                "source_files_checked_against_git": len(git.cache), "project_source_closure": len(closure["imports"]),
                "fresh_owned_roots": 19, "owned_artifact_companions": 114, "strict_inputs_stable": True,
                "borrowed_inventory_files": borrowed_count, "dependency_receipt_methods": kinds,
                "preserved_original_receipts_and_logs_verified": True, "borrowed_dependency_bodies_rehashed": False,
                "audit": audit, "acceptance": "original-evidence-bytes-and-audit-consistency-only; independent-original-contract-review-required"}
    finally:
        git.close()


def self_test(repo):
    """Exercise semantic corruption and archive attacks on small explicit fixtures.

    These are verifier fixtures, not Lean artifacts or purported compiler evidence.
    The production entry point always uses GitSources and independently supplied
    provider/run metadata; this test does not synthesize acceptance for a real run.
    """
    import copy
    source = (repo / (module_path(AUDIT) + ".lean")).read_bytes()
    scopes, heads = audit_scope(source)
    audit_rows = []
    for owner in sorted(scopes):
        names = scopes[owner]
        for name in names:
            audit_rows.append(("AXIOMS", {"name": name, "module": owner, "private": False,
                "required_public": True, "kind": heads[name][1], "axioms": sorted(STD3)}))
        audit_rows.append(("AXIOMS", {"name": "_private." + owner + ".0.fixture_generated", "module": owner,
            "private": True, "required_public": False, "kind": "definition", "axioms": []}))
        audit_rows.append(("ORIGIN", {"module": owner, "declarations": len(names) + 1,
            "private": 1, "required_public": len(names)}))
    audit_rows.append(("SUMMARY", {"origins": 18, "declarations": 59, "private": 18,
        "required_public": 41, "distinct_axioms": sorted(STD3)}))
    def audit_bytes(rows):
        return "".join("CONTINUATION_NEARBY_COORDINATES_" + kind + " " + json.dumps(row) + "\n"
                       for kind, row in rows).encode()
    tests = []
    def reject(label, operation):
        try:
            operation()
        except (ValueError, KeyError, TypeError, json.JSONDecodeError, tarfile.TarError, zipfile.BadZipFile, EOFError):
            tests.append(label)
        else:
            raise AssertionError("Corruption accepted: " + label)
    require(verify_audit(audit_bytes(audit_rows), source)["declarations"] == 59, "Nominal audit fixture failed")
    for marker, label in (("ORIGIN", "absent origin"), ("AXIOMS", "absent public head")):
        altered = copy.deepcopy(audit_rows)
        del altered[next(index for index, (kind, _) in enumerate(altered) if kind == marker)]
        reject(label, lambda altered=altered: verify_audit(audit_bytes(altered), source))
    altered = copy.deepcopy(audit_rows)
    altered[0][1]["axioms"].append("False.elim_as_axiom")
    reject("extra recursive axiom", lambda: verify_audit(audit_bytes(altered), source))
    altered = copy.deepcopy(audit_rows)
    del altered[next(index for index, (kind, row) in enumerate(altered) if kind == "AXIOMS" and row["private"])]
    reject("missing generated/private row", lambda: verify_audit(audit_bytes(altered), source))
    altered = copy.deepcopy(audit_rows)
    altered.append(copy.deepcopy(altered[0]))
    reject("duplicate declaration", lambda: verify_audit(audit_bytes(altered), source))

    with tempfile.TemporaryDirectory(prefix="nearby-receiver-self-test-") as temporary:
        directory = Path(temporary)
        dependency = "JainFirst.FixtureDependency"
        data = {module_path(module) + ".lean": b"module\n" for module in ROOTS | {dependency}}
        data[module_path(AUDIT) + ".lean"] = source
        data[module_path(PREFIX + "CoordinateJets") + ".lean"] += ("public import " + dependency + "\n").encode()
        for name in (*CONFIGS, SPEC, WORKFLOW, PROBE_WORKFLOW, INVERSE_PROBE_WORKFLOW, HELPER, BOOTSTRAP, "tools/lean/ci.py", "tools/lean/lean_gate.py"):
            data[name] = (repo / name).read_bytes()
        class FixtureGit:
            def read(self, name):
                return data[name]
            def digest(self, name):
                return sha(data[name])
        git = FixtureGit()
        head = "1" * 40
        inventory = {}
        def put(name, value):
            raw = value if isinstance(value, bytes) else (json.dumps(value, sort_keys=True) + "\n").encode()
            path = directory / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
            inventory[name] = {"sha256": sha(raw), "bytes": len(raw)}
        for name, value in data.items():
            if name != module_path(dependency) + ".lean":
                put("source/" + name, value)
        identity = expected_identity({name: sha(data[name]) for name in CONFIGS})
        closure = {"source_commit": head, "roots": sorted(ROOTS),
                   "imports": {module: lean_imports(data[module_path(module) + ".lean"]) for module in ROOTS | {dependency}},
                   "source_sha256": {module: sha(data[module_path(module) + ".lean"]) for module in ROOTS | {dependency}}}
        put("provenance/source-closure.json", closure)
        manifest = {"files": inventory, "identity": identity}
        verify_sources(manifest, directory, git, head)
        target = source_name(PREFIX + "CoordinateJets")
        original = (directory / target).read_bytes()
        put(target, original + b"-- altered checked source\n")
        reject("source changed with updated archive inventory", lambda: verify_sources(manifest, directory, git, head))
        put(target, original)
        run = STATE + "/runs/1234567890123456789"
        abi = sha(json.dumps(identity, sort_keys=True).encode())[:32]
        dep_outputs = {HOST_ROOT + "/.lake/build/lib/lean/" + module_path(dependency) + suffix:
                       sha((dependency + suffix).encode()) for suffix in SUFFIXES}
        borrowed = {run + "/strict/" + module_path(dependency) + suffix:
                    {"source": HOST_ROOT + "/.lake/build/lib/lean/" + module_path(dependency) + suffix,
                     "sha256": sha((dependency + suffix).encode())} for suffix in SUFFIXES}
        put("run/strict-inherited.json", {"owned_roots": sorted(ROOTS), "borrowed": borrowed,
                                         "inputs_stable": True, "acceptance": "dependency-progress-only"})
        plan = {"source_sha256": {module: closure["source_sha256"][module] for module in ROOTS}}
        records = []
        for module in [*sorted(OWNERS), AUDIT]:
            stem = "strict/" + module_path(module)
            outputs = {}
            for suffix in SUFFIXES:
                put("run/" + stem + suffix, (module + suffix).encode())
                outputs[stem + suffix] = inventory["run/" + stem + suffix]["sha256"]
            log = audit_bytes(audit_rows) if module == AUDIT else b""
            put("run/logs/" + module + ".log", log)
            tail = ["-DwarningAsError=true", "-j1", "-M10000", "-o", run + "/" + stem + ".olean",
                    "-i", run + "/" + stem + ".ilean", HOST_ROOT + "/" + module_path(module) + ".lean"]
            records.append({"module": module, "status": "passed", "exit_code": 0, "inputs_stable": True,
                "compiler_sha256": COMPILER_HASH, "source_sha256": plan["source_sha256"][module],
                "compiler_command": [REAL_COMPILER, *tail], "command": [STATE + "/toolchains/" + abi + "/bin/lean", *tail],
                "log_sha256": sha(log), "outputs_sha256": outputs, "imports_sha256": {}})
        strict = {"records": records, "audits": [AUDIT], "acceptance": "compiler-results-only-independent-audit-review-required"}
        put("run/strict-results.json", strict)
        verify_strict(manifest, directory, plan, identity, closure, dep_outputs)
        for field, value, label in (("status", "failed", "failed strict root"),
                                   ("inputs_stable", False, "unstable strict inputs"),
                                   ("source_sha256", "0" * 64, "changed strict source hash"),
                                   ("log_sha256", "0" * 64, "changed compiler log")):
            altered = copy.deepcopy(strict)
            altered["records"][0][field] = value
            put("run/strict-results.json", altered)
            reject(label, lambda: verify_strict(manifest, directory, plan, identity, closure, dep_outputs))
        altered = copy.deepcopy(strict)
        first_output = next(iter(altered["records"][0]["outputs_sha256"]))
        altered["records"][0]["outputs_sha256"][first_output] = "0" * 64
        put("run/strict-results.json", altered)
        reject("changed owned output", lambda: verify_strict(manifest, directory, plan, identity, closure, dep_outputs))
        altered = copy.deepcopy(strict)
        del altered["records"][0]["outputs_sha256"][first_output]
        put("run/strict-results.json", altered)
        reject("absent sixth companion", lambda: verify_strict(manifest, directory, plan, identity, closure, dep_outputs))
        put("run/strict-results.json", strict)
        _, all_outputs, prefix, _ = verify_strict(manifest, directory, plan, identity, closure, dep_outputs)
        inputs = {prefix + "/" + module_path(dependency) + suffix: dep_outputs[
                  HOST_ROOT + "/.lake/build/lib/lean/" + module_path(dependency) + suffix] for suffix in SUFFIXES}
        verify_inputs(inputs, PREFIX + "CoordinateJets", closure, identity, all_outputs, {}, set(), strict_prefix=prefix)
        inputs[next(iter(inputs))] = "0" * 64
        reject("stale imported project output", lambda: verify_inputs(inputs, PREFIX + "CoordinateJets", closure,
               identity, all_outputs, {}, set(), strict_prefix=prefix))

        original_names = {"receipt": f"provenance/qualified-originals/{dependency}/original-receipt.json",
                          "log": f"provenance/qualified-originals/{dependency}/compiler.log"}
        put(original_names["receipt"], b'{"fixture":"raw original receipt"}\n')
        put(original_names["log"], b"original compiler log\n")
        qualification = {"preserved_original_evidence": {}}
        for kind, name in original_names.items():
            qualification["original_" + kind + "_sha256"] = inventory[name]["sha256"]
            qualification["preserved_original_evidence"][kind] = {"path": name, **inventory[name]}
        preserved_evidence(directory, inventory, dependency, qualification)
        for kind in ("receipt", "log"):
            name = original_names[kind]
            saved = (directory / name).read_bytes()
            put(name, saved + b"altered\n")
            reject("altered preserved raw " + kind, lambda: preserved_evidence(directory, inventory, dependency, qualification))
            put(name, saved)
        altered = copy.deepcopy(qualification)
        del altered["preserved_original_evidence"]["log"]
        reject("missing preserved original log", lambda: preserved_evidence(directory, inventory, dependency, altered))
        stem = HOST_ROOT + "/.lake/build/lib/lean/" + module_path(dependency)
        raw_fresh = {"module": dependency, "exit_code": 0, "inputs_stable": True, "warningAsError": True,
            "compiler_sha256": COMPILER_HASH, "log_sha256": sha(b""), "inputs_sha256": {},
            "outputs_sha256": dep_outputs, "acceptance": "fresh-dependency-compiler-progress-only",
            "command": [STATE + "/toolchains/" + abi + "/bin/lean", "-j1", "-M10000", "-DwarningAsError=true",
                        "-o", stem + ".olean", "-i", stem + ".ilean", HOST_ROOT + "/" + module_path(dependency) + ".lean"]}
        fresh_record(raw_fresh, dependency, sha(b""), abi)
        altered = copy.deepcopy(raw_fresh)
        altered["exit_code"] = 1
        reject("failed original fresh dependency", lambda: fresh_record(altered, dependency, sha(b""), abi))
        altered = copy.deepcopy(raw_fresh)
        altered["inputs_stable"] = False
        reject("unstable original fresh dependency", lambda: fresh_record(altered, dependency, sha(b""), abi))

        def archive_fixture(label, *, member="source/example", content=b"example",
                            recorded=b"example", link=False, duplicate=False, trailing=False, oversize=False):
            outer_manifest = {"files": {member: {"sha256": sha(recorded),
                "bytes": MAX_FILES_BYTES if oversize else len(recorded)}}}
            raw = (json.dumps(outer_manifest) + "\n").encode()
            plain = io.BytesIO()
            with tarfile.open(fileobj=plain, mode="w") as tar:
                for name, value in [("manifest.json", raw), (member, content), *([(member, content)] if duplicate else [])]:
                    entry = tarfile.TarInfo(name)
                    entry.size = len(value)
                    if link and name == member:
                        entry.type, entry.linkname, entry.size = tarfile.SYMTYPE, "../../escape", 0
                    tar.addfile(entry, io.BytesIO(value) if entry.isfile() else None)
            packed = gzip.compress(plain.getvalue() + (b"X" * 512 if trailing else b""))
            zip_path = directory / (label + ".zip")
            with zipfile.ZipFile(zip_path, "w") as outer:
                outer.writestr("manifest.json", raw)
                outer.writestr("evidence.tar.gz", packed)
                outer.writestr("evidence.sha256", sha(packed) + "  evidence.tar.gz\n")
            destination = directory / label
            destination.mkdir()
            return zip_path, destination
        archive, destination = archive_fixture("nominal")
        receive_archive(archive, destination)
        provider = {"id": 123, "expired": False, "name": "continuation-nearby-check-5f89-456-1",
                    "size_in_bytes": archive.stat().st_size, "digest": "sha256:" + file_hash(archive),
                    "workflow_run": {"id": 456, "head_sha": head, "head_branch": BRANCH}}
        producer = {"id": 456, "run_attempt": 1, "head_sha": head, "head_branch": BRANCH,
                    "repository": {"full_name": REPOSITORY}, "path": WORKFLOW,
                    "event": "push", "status": "completed", "conclusion": "success"}
        verify_provider(archive, provider, producer, 123, 456, 1, head)
        for field, value, label in (("digest", "sha256:" + "0" * 64, "provider digest differs"),
                                    ("size_in_bytes", archive.stat().st_size + 1, "provider size differs"),
                                    ("id", 124, "provider artifact id differs")):
            altered = copy.deepcopy(provider)
            altered[field] = value
            reject(label, lambda altered=altered: verify_provider(archive, altered, producer, 123, 456, 1, head))
        for field, value, label in (("head_sha", "2" * 40, "producer source differs"),
                                    ("path", PROBE_WORKFLOW, "diagnostic producer workflow"),
                                    ("conclusion", "failure", "failed provider run"),
                                    ("head_branch", "main", "wrong provider branch")):
            altered = copy.deepcopy(producer)
            altered[field] = value
            reject(label, lambda altered=altered: verify_provider(archive, provider, altered, 123, 456, 1, head))
        substitute = directory / "reconstructed-substitute.zip"
        altered_bytes = bytearray(archive.read_bytes())
        altered_bytes[-1] ^= 1
        substitute.write_bytes(altered_bytes)
        reject("same-sized substitute ZIP", lambda: verify_provider(substitute, provider, producer, 123, 456, 1, head))
        for label, kwargs in (
                ("changed tar bytes", {"content": b"altered"}),
                ("tar traversal", {"member": "source/../escape"}),
                ("tar symlink", {"link": True}),
                ("duplicate tar member", {"duplicate": True}),
                ("trailing tar data", {"trailing": True}),
                ("oversize declared inventory", {"oversize": True})):
            archive, destination = archive_fixture(label.replace(" ", "_"), **kwargs)
            reject(label, lambda archive=archive, destination=destination: receive_archive(archive, destination))
    for value in ("../escape", "/absolute", "a//b", "a/./b", "a\\b", "", "."):
        reject("path " + repr(value), lambda value=value: safe_name(value))
    reject("duplicate JSON key", lambda: decode(b'{"a":1,"a":2}'))
    print(json.dumps({"self_test": "passed", "negative_cases": len(tests), "cases": tests,
                      "scope": "small verifier fixtures; not Lean compilation or real evidence acceptance"}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="mode", required=True)
    check = subparsers.add_parser("verify", help="Verify only the untouched original GitHub artifact ZIP")
    check.add_argument("--archive", type=Path, required=True)
    check.add_argument("--artifact-provider", type=Path, required=True)
    check.add_argument("--producer-run", type=Path, required=True)
    check.add_argument("--artifact-id", type=int, required=True)
    check.add_argument("--run-id", type=int, required=True)
    check.add_argument("--attempt", type=int, required=True)
    check.add_argument("--expected-head", required=True)
    check.add_argument("--repo", type=Path, default=Path.cwd())
    check.add_argument("--work-dir", type=Path)
    check.add_argument("--output", type=Path, required=True)
    test = subparsers.add_parser("self-test", help="Run bounded semantic-corruption and archive tests")
    test.add_argument("--repo", type=Path, default=Path.cwd())
    args = parser.parse_args()
    if args.mode == "self-test":
        self_test(args.repo.resolve())
        return
    require(not args.output.exists(), "Refusing to overwrite an existing verification receipt")
    metadata = {}
    for name in ("artifact_provider", "producer_run"):
        path = getattr(args, name)
        require(path.is_file() and not path.is_symlink() and path.stat().st_size < 4 * 1024**2,
                "Missing, linked or unbounded independent GitHub metadata")
        metadata[name] = path.read_bytes()
    archive_hash = verify_provider(args.archive, decode(metadata["artifact_provider"]), decode(metadata["producer_run"]),
        args.artifact_id, args.run_id, args.attempt, args.expected_head)
    with tempfile.TemporaryDirectory(prefix="verify-nearby-original-", dir=args.work_dir) as temporary:
        manifest, directory, gzip_hash = receive_archive(args.archive, Path(temporary))
        result = verify_bundle(manifest, directory, args.repo.resolve(), args.expected_head, args.run_id, args.attempt)
        require(file_hash(args.archive) == archive_hash, "Original artifact changed while being verified")
        result.update(schema="continuation-nearby-original-artifact-verification-5f89/v1",
            artifact_id=args.artifact_id, original_zip_sha256=archive_hash,
            original_zip_bytes=args.archive.stat().st_size, original_gzip_sha256=gzip_hash,
            manifest_sha256=file_hash(directory / "manifest.json"), archive_files=len(manifest["files"]) + 1,
            independent_provider_json_sha256=sha(metadata["artifact_provider"]),
            independent_run_json_sha256=sha(metadata["producer_run"]), verifier_sha256=file_hash(__file__))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as output:
        output.write(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("CONTINUATION_NEARBY_ORIGINAL_EVIDENCE_VERIFIED " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, json.JSONDecodeError, tarfile.TarError, zipfile.BadZipFile, EOFError) as error:
        raise SystemExit("VERIFICATION_REJECTED: " + str(error))
