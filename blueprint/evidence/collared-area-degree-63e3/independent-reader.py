#!/usr/bin/env python3
"""Independent original-byte evidence reader. No Lean/Lake, archived code, or network.

Reads ZIP/tar members without extracting paths. Uses only Python's standard
library and read-only Git object access. Passing means byte/receipt/transcript
consistency, not a fresh proof replay or mathematical/action acceptance.
"""
from __future__ import annotations

import argparse
import contextlib
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import tempfile
import zipfile

ACTION = "cylindrical-continuation-energy--equal-end-area-degree"
REPO = "gexahedron/unit-vector-flows-lean"
PREFIX = "JainFirst.Unconditional.ContinuationCollaredAreaDegree."
OWNER_COUNTS = {"ActualClasses": (3, 0), "Core": (4, 0), "LowerDegree": (8, 3),
                "SelectedApplication": (2, 0), "SelectedRelativeApplication": (2, 0),
                "UpperArea": (3, 0), "UpperDegree": (1, 0), "UpperFrozenDegree": (2, 0)}
OWNERS = {PREFIX + name for name in OWNER_COUNTS}
AUDIT = PREFIX + "Audit"
ROOTS = OWNERS | {AUDIT}
STD3 = {"propext", "Classical.choice", "Quot.sound"}
CONFIGS = {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}
SPEC = "ci/lean/contributions/collared-area-degree-20261208-63e3.json"
WORKFLOW = ".github/workflows/collared-area-degree-check-63e3.yml"
CI, GATE = "tools/lean/ci.py", "tools/lean/lean_gate.py"
PACKAGER = "tools/lean/collared_area_degree_evidence_63e3.py"
HOSTED_VERIFIER = "tools/lean/collared_area_degree_verify_63e3.py"
SOURCES = CONFIGS | {SPEC, WORKFLOW, CI, GATE, PACKAGER, HOSTED_VERIFIER} | {
    m.replace(".", "/") + ".lean" for m in ROOTS}
PARTS = {".olean", ".olean.private", ".olean.server", ".ilean"}
HASH = re.compile(r"[0-9a-f]{64}\Z")
COMMIT = re.compile(r"[0-9a-f]{40}\Z")
MAX_ARCHIVE, MAX_CONTENTS = 128 * 1024**2, 384 * 1024**2
MAX_TEXT, MAX_SAVED_TEXT = 64 * 1024**2, 160 * 1024**2
GOOD = "strict-roots-passed-review-required"


class Rejected(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise Rejected(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def decode(raw, label):
    def reject_constant(value):
        raise Rejected(f"Non-finite JSON number in {label}: {value}")
    try:
        text = raw.decode("utf-8") if isinstance(raw, bytes) else raw
        return json.loads(text, object_pairs_hook=unique_keys, parse_constant=reject_constant)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise Rejected(f"Invalid UTF-8/JSON in {label}: {error}") from error


def path_name(name, absolute=False):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         f"Invalid path: {name!r}")
    path = PurePosixPath(name)
    need(path.is_absolute() == absolute and ".." not in path.parts
         and path.as_posix() == name and name != ".", f"Noncanonical path: {name!r}")
    return path


def hash_value(value, label):
    need(isinstance(value, str) and HASH.fullmatch(value), f"Invalid SHA-256: {label}")


def natural(value, label):
    need(type(value) is int and value >= 0, f"Invalid nonnegative integer: {label}")


def indexed(rows, key, label):
    need(isinstance(rows, list), f"{label} is not a list")
    result = {}
    for row in rows:
        need(isinstance(row, dict) and isinstance(row.get(key), str), f"Bad {label} row")
        need(row[key] not in result, f"Duplicate {label}: {row[key]}")
        result[row[key]] = row
    return result


class BoundedReader:
    def __init__(self, stream, limit):
        self.stream, self.limit, self.count = stream, limit, 0

    def read(self, size=-1):
        remaining = self.limit - self.count
        data = self.stream.read(min(size if size >= 0 else remaining + 1, remaining + 1))
        self.count += len(data)
        need(self.count <= self.limit, "Decompressed tar exceeds hard budget")
        return data


def read_tar(stream, outer_manifest=None):
    manifest, inventory, seen, saved, memory = None, None, {}, {}, 0
    with gzip.GzipFile(fileobj=stream, mode="rb") as gz:
        bounded = BoundedReader(gz, MAX_CONTENTS + 32 * 1024**2)
        with tarfile.open(fileobj=bounded, mode="r|", ignore_zeros=True) as tar:
            for entry in tar:
                path_name(entry.name)
                need(len(seen) < 20000 and entry.name not in seen, "Duplicate/excess tar member")
                need(entry.isfile() and not entry.issym() and not entry.islnk() and not entry.sparse,
                     f"Nonregular/sparse tar member: {entry.name}")
                need(0 <= entry.size <= MAX_CONTENTS, f"Oversize member: {entry.name}")
                source = tar.extractfile(entry)
                need(source is not None, f"Unreadable member: {entry.name}")
                if manifest is None:
                    need(entry.name == "manifest.json" and entry.size <= MAX_TEXT,
                         "First regular member must be scoped manifest")
                    raw = source.read()
                    need(len(raw) == entry.size, "Truncated manifest")
                    need(outer_manifest is None or raw == outer_manifest, "Outer/embedded manifest differs")
                    manifest = decode(raw, "embedded manifest")
                    need(manifest.get("schema") == "collared-area-degree-scoped-check-evidence-63e3/v1", "Manifest schema")
                    inventory = manifest.get("files")
                    need(isinstance(inventory, dict) and 0 < len(inventory) < 20000, "Bad inventory")
                    total = 0
                    for name, binding in inventory.items():
                        path_name(name)
                        need(name.startswith(("run/", "source/")) and isinstance(binding, dict), "Bad inventory path")
                        hash_value(binding.get("sha256"), name)
                        natural(binding.get("bytes"), name)
                        total += binding["bytes"]
                    need(total == manifest.get("uncompressed_bytes") and total <= MAX_CONTENTS, "Inventory budget/total")
                    saved[entry.name], memory = raw, len(raw)
                    seen[entry.name] = {"sha256": sha(raw), "bytes": len(raw)}
                    continue
                need(entry.name in inventory and entry.size == inventory[entry.name]["bytes"], f"Unexpected size/member: {entry.name}")
                keep = entry.name.startswith("source/") or entry.name.endswith(".json") or entry.name in {
                    f"run/logs/{AUDIT}.log", "run/logs/fresh-driver.log"}
                if keep:
                    need(entry.size <= MAX_TEXT and memory + entry.size <= MAX_SAVED_TEXT, "Text memory budget")
                digest, count, chunks = hashlib.sha256(), 0, [] if keep else None
                for block in iter(lambda: source.read(1024 * 1024), b""):
                    count += len(block)
                    digest.update(block)
                    if keep:
                        chunks.append(block)
                need(count == entry.size and digest.hexdigest() == inventory[entry.name]["sha256"], f"Member bytes/hash: {entry.name}")
                seen[entry.name] = {"sha256": digest.hexdigest(), "bytes": count}
                if keep:
                    saved[entry.name] = b"".join(chunks)
                    memory += count
        while bounded.read(1024 * 1024):
            pass
    need(manifest is not None and set(seen) == set(inventory) | {"manifest.json"}, "Tar inventory mismatch")
    return manifest, inventory, saved, seen


def read_original(path, expected, manifest_path=None, checksum_path=None, verification_path=None):
    hash_value(expected.get("artifact_sha256"), "external original-artifact pin")
    hash_value(expected.get("archive_sha256"), "external inner-archive pin")
    need(file_sha(path) == expected["artifact_sha256"], "Original artifact hash differs from external pin")
    manifest = Path(manifest_path).read_bytes() if manifest_path else None
    checksum = Path(checksum_path).read_bytes() if checksum_path else None
    verification = Path(verification_path).read_bytes() if verification_path else None
    outer = {}
    with contextlib.ExitStack() as stack:
        if expected.get("artifact_format") == "zip":
            need(Path(path).stat().st_size <= 160 * 1024**2, "ZIP transfer budget")
            archive = stack.enter_context(zipfile.ZipFile(path))
            entries = archive.infolist()
            need(len(entries) <= 32 and len({e.filename for e in entries}) == len(entries), "Duplicate/excess ZIP members")
            files, prefix, total = {}, None, 0
            for entry in entries:
                rel = path_name(entry.filename.rstrip("/") if entry.is_dir() else entry.filename)
                mode = entry.external_attr >> 16
                need(not entry.flag_bits & 1 and not stat.S_ISLNK(mode), "Encrypted/linked ZIP member")
                if entry.is_dir():
                    need(stat.S_IFMT(mode) in (0, stat.S_IFDIR), "ZIP directory mode")
                    continue
                need(stat.S_IFMT(mode) in (0, stat.S_IFREG) and entry.compress_type in
                     (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ZIP member mode/compression")
                need(rel.name in {"evidence.tar.gz", "manifest.json", "evidence.sha256", "verification.json"}, "Unknown ZIP payload")
                prefix = rel.parent if prefix is None else prefix
                need(prefix == rel.parent and rel.name not in files, "Ambiguous ZIP directory")
                total += entry.file_size
                need(total <= 160 * 1024**2, "ZIP expanded budget")
                files[rel.name] = entry
            need({"evidence.tar.gz", "manifest.json", "evidence.sha256"} <= files.keys(), "Missing ZIP payloads")
            inner = stack.enter_context(tempfile.SpooledTemporaryFile(max_size=8 * 1024**2))
            for name, entry in files.items():
                cap = MAX_ARCHIVE if name == "evidence.tar.gz" else MAX_TEXT
                need(entry.file_size <= cap, "ZIP payload budget")
                digest, count, chunks = hashlib.sha256(), 0, [] if name != "evidence.tar.gz" else None
                with archive.open(entry) as source:
                    for block in iter(lambda: source.read(1024 * 1024), b""):
                        count += len(block)
                        need(count <= cap, "ZIP stream budget")
                        digest.update(block)
                        inner.write(block) if chunks is None else chunks.append(block)
                need(count == entry.file_size, "ZIP size/CRC readback")
                outer[name] = {"sha256": digest.hexdigest(), "bytes": count, "original_name": entry.filename}
                if chunks is not None:
                    raw = b"".join(chunks)
                    old = {"manifest.json": manifest, "evidence.sha256": checksum, "verification.json": verification}[name]
                    need(old is None or old == raw, "External and ZIP payload differ")
                    if name == "manifest.json":
                        manifest = raw
                    elif name == "evidence.sha256":
                        checksum = raw
                    else:
                        verification = raw
            archive_hash = outer["evidence.tar.gz"]["sha256"]
            inner.seek(0)
        else:
            need(expected.get("artifact_format") == "tar.gz" and Path(path).stat().st_size <= MAX_ARCHIVE,
                 "Choose explicit zip/tar.gz within transfer budget")
            inner = stack.enter_context(Path(path).open("rb"))
            archive_hash = file_sha(path)
        need(archive_hash == expected["archive_sha256"], "Inner archive hash differs from external pin")
        if checksum is not None:
            need(checksum.decode("utf-8").split() == [archive_hash, "evidence.tar.gz"], "Checksum receipt mismatch")
        packet = read_tar(inner, manifest)
    # Failed controls may intentionally lack this success-only receipt.
    if expected.get("require_hosted_verification", True):
        need(verification is not None, "Missing required hosted verification receipt")
    return (*packet, outer, decode(verification, "hosted verification") if verification else None)


def git_bytes(repo, *arguments):
    # Read only existing objects; neither partial-clone hydration nor hooks run.
    env = os.environ.copy()
    env.update(GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0",
               GIT_NO_REPLACE_OBJECTS="1", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    result = subprocess.run(["git", "--no-replace-objects", "-c", "core.fsmonitor=false",
                             "-C", str(repo), *arguments], env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=30, check=False)
    need(result.returncode == 0, "Local Git object check failed: " + " ".join(arguments)
         + ": " + result.stderr.decode(errors="replace")[:1500])
    return result.stdout


def source_and_provenance(repo, expected, profile, manifest, inventory, saved, plan, identity):
    keys = {"GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_WORKFLOW_SHA",
            "GITHUB_EVENT_NAME", "GITHUB_SHA", "PR_HEAD_SHA", "BASE_SHA", "CHECKED_BASE_SHA"}
    producer = manifest["producer"]
    need(set(producer) == keys and producer == expected["producer"], "Producer differs from external run pins")
    need(producer["GITHUB_REPOSITORY"] == REPO and producer["GITHUB_EVENT_NAME"] == "pull_request",
         "Unexpected repository/event")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        need(isinstance(producer[key], str) and producer[key].isdigit() and int(producer[key]) > 0,
             "Malformed external run/attempt")
    for key in ("GITHUB_WORKFLOW_SHA", "GITHUB_SHA", "PR_HEAD_SHA", "BASE_SHA", "CHECKED_BASE_SHA"):
        need(isinstance(producer[key], str) and COMMIT.fullmatch(producer[key]), "Malformed commit pin: " + key)
    checked, head, base = producer["GITHUB_SHA"], producer["PR_HEAD_SHA"], producer["CHECKED_BASE_SHA"]
    need(manifest["source_commit"] == plan["source_commit"] == checked, "Checked commit mismatch")
    parents = git_bytes(repo, "rev-list", "--parents", "-n", "1", checked).decode().split()
    need(parents == [checked, base, head], "Checked integration does not have exact base/head parents")
    git_bytes(repo, "merge-base", "--is-ancestor", producer["BASE_SHA"], base)
    need(plan["base"] == plan["comparison_base"] == base, "Plan base is not actual integration parent")
    changed = git_bytes(repo, "diff", "--no-renames", "--name-only", base, checked, "--").decode().splitlines()
    need(plan["changed_paths"] == changed, "Planned changes differ from exact checked Git tree")
    need(set(profile["source_sha256"]) == SOURCES, "External reviewed source inventory differs")
    if profile.get("require_pr_head_sha") is not None:
        need(head == profile["require_pr_head_sha"], "Selected reviewed profile requires another PR head")
    need({name[7:] for name in inventory if name.startswith("source/")} == SOURCES,
         "Archive does not contain exactly the reviewed eighteen sources/configurations/scripts")
    for path in sorted(SOURCES):
        raw = saved["source/" + path]
        digest = sha(raw)
        need(digest == profile["source_sha256"][path], "Source differs from independent review: " + path)
        need(raw == git_bytes(repo, "show", checked + ":" + path), "Source differs from checked Git object: " + path)
        need(raw == git_bytes(repo, "show", head + ":" + path), "Source differs from original PR head: " + path)
        if path in CONFIGS | {CI, GATE}:
            need(raw == git_bytes(repo, "show", base + ":" + path), "Common gate/configuration changed: " + path)
    need(saved["source/" + WORKFLOW] == git_bytes(repo, "show", producer["GITHUB_WORKFLOW_SHA"] + ":" + WORKFLOW),
         "Executed workflow source differs from packaged/pinned workflow")
    need(identity == expected["identity"] and identity == manifest["identity"], "Compiler/configuration identity differs from external pin")
    need(set(identity) == {"schema", "platform", "architecture", "compiler_version", "compiler_sha256",
                           "lake_version", "configuration"} and identity["schema"] == "jain-lean-checkpoint-v1",
         "Common identity schema")
    need(identity["platform"] == "Linux" and isinstance(identity["architecture"], str), "Expected Linux producer")
    hash_value(identity["compiler_sha256"], "compiler")
    need(identity["configuration"] == {p: sha(saved["source/" + p]) for p in CONFIGS}, "Configuration identity hashes")
    return producer


def marker_rows(log, marker):
    rows = []
    for line in log.splitlines():
        if marker in line:
            need(line.count(marker) == 1, "Duplicated marker within audit line")
            rows.append(decode(line.split(marker, 1)[1].strip(), marker))
    return rows


def unique_strings(value, label):
    need(isinstance(value, list) and all(isinstance(s, str) for s in value)
         and len(value) == len(set(value)), "Malformed or repeated " + label)
    return set(value)


def inspect_audit(saved, pins):
    expected_heads = indexed(pins["required_public_heads"], "name", "external required public head")
    need(len(expected_heads) == 28 and {v["module"] for v in expected_heads.values()} == OWNERS,
         "Independent public-head inventory/scope")
    source = saved["source/" + AUDIT.replace(".", "/") + ".lean"].decode()
    parsed = re.findall(r'\(`([A-Za-z0-9_.]+),\s*`([A-Za-z0-9_.]+),\s*"(theorem|definition)"\)', source)
    source_heads = indexed([dict(name=n, module=m, kind=k) for n, m, k in parsed], "name", "source required head")
    need(source_heads == expected_heads, "Pinned public-head inventory differs from actual Audit source")
    public_imports = set(re.findall(r"^public import ([A-Za-z0-9_.]+)$", source, re.M))
    all_imports = set(re.findall(r"^import all ([A-Za-z0-9_.]+)$", source, re.M))
    need(public_imports == all_imports == OWNERS, "Audit does not directly export/import-all all eight owners")
    log = saved[f"run/logs/{AUDIT}.log"].decode()
    public = indexed(marker_rows(log, "COLLARED_AREA_DEGREE_PUBLIC "), "name", "public transcript head")
    declarations = indexed(marker_rows(log, "COLLARED_AREA_DEGREE_AXIOMS "), "name", "actual-origin declaration")
    origins = indexed(marker_rows(log, "COLLARED_AREA_DEGREE_ORIGIN "), "module", "origin transcript")
    totals = marker_rows(log, "COLLARED_AREA_DEGREE_TOTAL ")
    need(set(public) == set(expected_heads) and set(origins) == OWNERS and len(totals) == 1,
         "Audit public/origin/total inventory incomplete")
    for name, row in public.items():
        need({k: row[k] for k in ("name", "module", "kind")} == expected_heads[name], "Public owner/kind: " + name)
        need(isinstance(row["type"], str) and row["type"].strip(), "Missing full elaborated type: " + name)
        need("⋯" not in row["type"], "Omitted expression in public type: " + name)
        unique_strings(row["level_parameters"], "universe parameter list")
        natural(row["type_fingerprint"], "type fingerprint")
    for name, row in declarations.items():
        need(row["module"] in OWNERS and unique_strings(row["axioms"], "recursive axiom list") <= STD3,
             "Unexpected actual origin or recursive axiom: " + name)
        need(row["kind"] in {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"},
             "Unknown declaration kind: " + name)
        need(all(type(row[k]) is bool for k in ("private", "exported", "required_public"))
             and row["required_public"] == (name in public), "Invalid declaration flags: " + name)
        natural(row["type_fingerprint"], "declaration fingerprint")
        if name in public:
            need(row["exported"] and not row["private"] and all(row[k] == public[name][k]
                 for k in ("module", "kind", "type_fingerprint")), "Public/exhaustive cross-link: " + name)
    need(set(public) <= set(declarations), "Public heads absent from exhaustive origin inventory")
    for owner, origin in origins.items():
        ds = [row for row in declarations.values() if row["module"] == owner]
        ps = [row for row in public.values() if row["module"] == owner]
        thms, defs = OWNER_COUNTS[owner.removeprefix(PREFIX)]
        need(ds and len(ps) == thms + defs and sum(p["kind"] == "theorem" for p in ps) == thms
             and sum(p["kind"] == "definition" for p in ps) == defs, "Origin public-head split: " + owner)
        counts = {"declarations": len(ds), "private": sum(d["private"] for d in ds),
                  "exported": sum(d["exported"] for d in ds), "required_public": len(ps),
                  "required_theorems": thms, "required_definitions": defs, "required_inductives": 0}
        for key, value in counts.items():
            need(type(origin[key]) is int and origin[key] == value, "Dynamic origin count: " + owner + ":" + key)
        need(unique_strings(origin["distinct_axioms"], "origin axiom union") == {a for d in ds for a in d["axioms"]},
             "Origin axiom union: " + owner)
    total = totals[0]
    counts = {"modules": len(OWNERS), "declarations": len(declarations),
              "private": sum(d["private"] for d in declarations.values()),
              "exported": sum(d["exported"] for d in declarations.values()),
              "required_public": len(public), "required_theorems": 25,
              "required_definitions": 3, "required_inductives": 0}
    for key, value in counts.items():
        need(type(total[key]) is int and total[key] == value, "Dynamic audit total: " + key)
    need(unique_strings(total["allowed_axioms"], "allowed axioms") == STD3
         and unique_strings(total["distinct_axioms"], "global axiom union") == {a for d in declarations.values() for a in d["axioms"]},
         "Recursive axiom totals")
    return public, declarations, origins, total


def owned_module_for_path(path):
    text = path.as_posix()
    for module in ROOTS:
        stem = module.replace(".", "/")
        if text.startswith(stem + ".") and "/" not in text[len(stem):]:
            return module
    return None


def inspect_receipts(saved, inventory, expected, plan, identity):
    strict = decode(saved["run/strict-results.json"], "strict results")
    inherited = decode(saved["run/strict-inherited.json"], "inherited inventory")
    need(strict["audits"] == [AUDIT] and strict["acceptance"] ==
         "compiler-results-only-independent-audit-review-required", "Strict audit scope/acceptance")
    need(inherited["owned_roots"] == sorted(ROOTS) and inherited["inputs_stable"] is True
         and inherited["acceptance"] == "dependency-progress-only", "Borrowed scope/stability/acceptance")
    records = indexed(strict["records"], "module", "fresh root")
    need(set(records) == ROOTS, "Not exactly nine strict roots")
    # Infer remote locations from the receipt, never resolve them on this host.
    first = records[AUDIT]["compiler_command"]
    need(isinstance(first, list) and len(first) == 9, "Strict command arity")
    source_path, output_path = path_name(first[8], True), path_name(first[5], True)
    relative_source = PurePosixPath(AUDIT.replace(".", "/") + ".lean")
    relative_output = PurePosixPath("strict/" + AUDIT.replace(".", "/") + ".olean")
    need(source_path.parts[-len(relative_source.parts):] == relative_source.parts
         and output_path.parts[-len(relative_output.parts):] == relative_output.parts,
         "Cannot recover producer source/run roots")
    remote_repo = source_path.parents[len(relative_source.parts) - 1]
    run = output_path.parents[len(relative_output.parts) - 1]
    need(run.parent.name == "runs" and run.name.isdigit(), "Unexpected producer run directory")
    state, fresh = run.parent.parent, run / "strict"
    abi = sha(json.dumps(identity, sort_keys=True).encode())[:32]
    gate = state / "toolchains" / abi / "bin" / "lean"
    compiler = path_name(expected["real_compiler_path"], True)
    driver = saved["run/logs/fresh-driver.log"].decode().splitlines()
    outputs, parts = {}, {}
    for module, record in records.items():
        need(record["status"] == "passed" and type(record["exit_code"]) is int and record["exit_code"] == 0
             and record["inputs_stable"] is True, "Failed or unstable fresh root: " + module)
        need(record["source_sha256"] == plan["source_sha256"][module]
             and record["compiler_sha256"] == identity["compiler_sha256"], "Fresh source/compiler identity: " + module)
        need(record["log_sha256"] == inventory[f"run/logs/{module}.log"]["sha256"], "Fresh log hash: " + module)
        for key in ("started_unix", "elapsed_seconds"):
            need(type(record[key]) in (int, float) and record[key] >= 0, "Invalid timing receipt: " + module)
        stem = PurePosixPath("strict/" + module.replace(".", "/"))
        arguments = ["-DwarningAsError=true", "-j1", "-M10000", "-o", str(run / (str(stem) + ".olean")),
                     "-i", str(run / (str(stem) + ".ilean")), str(remote_repo / (module.replace(".", "/") + ".lean"))]
        need(record["compiler_command"] == [str(compiler), *arguments]
             and record["command"] == [str(gate), *arguments], "Unexpected strict invocation: " + module)
        need(driver.count("+ " + " ".join(record["command"])) == 1, "Fresh driver/command link: " + module)
        packaged = {name[4:]: binding["sha256"] for name, binding in inventory.items()
                    if name.startswith("run/" + str(stem) + ".")}
        declared = record["outputs_sha256"]
        need(isinstance(declared, dict) and declared == packaged, "Unpackaged/unrecorded owned companion: " + module)
        suffixes = {name[len(str(stem)):] for name in declared}
        need(PARTS <= suffixes and all("/" not in suffix and suffix.startswith(".") for suffix in suffixes),
             "Missing mandatory or invalid Lean output companion: " + module)
        parts[module] = sorted(suffixes)
        for name, digest in declared.items():
            path_name(name)
            hash_value(digest, name)
            path = str(run / name)
            need(path not in outputs, "Duplicate emitted owned output")
            outputs[path] = digest
    need({name for name in inventory if name.startswith("run/strict/")} ==
         {"run/" + name for row in records.values() for name in row["outputs_sha256"]},
         "Archive strict namespace contains unrecorded output")
    borrowed = inherited["borrowed"]
    need(isinstance(borrowed, dict) and borrowed, "Borrowed inventory empty/absent")
    for name, binding in borrowed.items():
        path = path_name(name, True)
        need(path.is_relative_to(fresh), "Borrowed artifact is outside private fresh namespace")
        relative = path.relative_to(fresh)
        need(owned_module_for_path(relative) is None, "Cached owned output leaked into borrowed namespace")
        hash_value(binding["sha256"], "borrowed artifact")
        source = path_name(binding["source"], True)
        need(source == remote_repo / ".lake/build/lib/lean" / relative, "Borrowed source/destination mapping")
    for module, record in records.items():
        imported = record["imports_sha256"]
        need(isinstance(imported, dict) and imported, "Missing imported-input receipts: " + module)
        for name, digest in imported.items():
            path = path_name(name, True)
            hash_value(digest, "imported artifact")
            if path.is_relative_to(fresh):
                if name in outputs:
                    need(digest == outputs[name], "Owned imported bytes differ from fresh output")
                else:
                    need(name in borrowed and digest == borrowed[name]["sha256"], "Fresh borrowed import missing from stable inventory")
            else:
                # Every project-owned module must resolve to this run's fresh namespace.
                need(not any(name.endswith("/" + m.replace(".", "/") + suffix)
                             for m in ROOTS for suffix in parts[m]), "Owned import resolved to a stale external output")
        source = saved["source/" + module.replace(".", "/") + ".lean"].decode()
        direct = set(re.findall(r"^(?:public\s+)?import(?:\s+all)?\s+([A-Za-z0-9_.]+)", source, re.M)) & ROOTS
        for dependency in direct:
            stem = str(fresh / dependency.replace(".", "/"))
            for name, digest in outputs.items():
                if name.startswith(stem + "."):
                    need(imported.get(name) == digest, "Owned direct import does not use all fresh companions: " + module + " <- " + dependency)
    return records, borrowed, outputs, parts, {"repo": str(remote_repo), "run": str(run), "state": str(state),
                                            "gate": str(gate), "compiler": str(compiler)}


def check_packet(args, expected, pins, progress):
    profile = pins["source_profiles"][args.profile]
    manifest, inventory, saved, seen, outer, hosted = read_original(
        args.artifact, expected, args.manifest, args.checksum, args.hosted_verification)
    progress.update(original_artifact_sha256=file_sha(args.artifact), archive_sha256=expected["archive_sha256"],
                    archive_members_rehashed=len(seen), archive_inventory_bytes=manifest["uncompressed_bytes"],
                    original_zip_members=outer, observed_build_status=manifest.get("build_status"),
                    observed_source_commit=manifest.get("source_commit"))
    summary = decode(saved["run/summary.json"], "common summary")
    # Deliberately before profile/Git checks: the genuine failed artifact must fail for failure.
    need(manifest.get("build_status") == GOOD and summary.get("status") == GOOD
         and type(summary.get("exit_code")) is int and summary["exit_code"] == 0,
         "Fresh build did not pass: manifest=" + str(manifest.get("build_status"))
         + ", summary=" + str(summary.get("status")) + ", exit=" + str(summary.get("exit_code")))
    need(expected["purpose"] == "acceptance-review" and expected.get("require_hosted_verification") is True,
         "A passing review requires final external pins and the hosted success receipt")
    need(manifest["action"] == ACTION and manifest["owned_roots"] == sorted(ROOTS)
         and manifest["audit_roots"] == [AUDIT], "Manifest action/scope")
    need(manifest["strict_results_present"] is True and manifest["borrowed_inventory_present"] is True
         and manifest["borrowed_dependency_files_included"] is False, "Manifest evidence flags")
    need(manifest["acceptance"] == "compiler-evidence-only-independent-axiom-and-original-contract-review-required",
         "Manifest acceptance field")
    required = {"run/plan.json", "run/summary.json", "run/strict-results.json", "run/strict-inherited.json",
                "run/logs/incremental.log", "run/logs/fresh-driver.log"} | {f"run/logs/{m}.log" for m in ROOTS}
    need(required <= set(inventory), "Missing complete common build/strict/audit evidence")
    spec, plan = decode(saved["source/" + SPEC], "contribution"), decode(saved["run/plan.json"], "plan")
    need(spec["action"] == ACTION and spec["roots"] == sorted(OWNERS) and spec["audits"] == [AUDIT], "Contribution scope")
    need(plan["schema"] == summary["schema"] == "jain-lean-checkpoint-v1" and summary["plan"] == plan
         and summary["acceptance"] == "none", "Common plan/summary schema or premature acceptance")
    need(plan["action"] == ACTION and plan["roots"] == sorted(ROOTS) and plan["audits"] == [AUDIT]
         and plan["whole_project"] is False, "Exact planned fresh roots")
    need(plan["source_sha256"] == {m: sha(saved["source/" + m.replace(".", "/") + ".lean"]) for m in ROOTS},
         "Plan does not bind all exact owned sources")
    identity = summary["identity"]
    producer = source_and_provenance(args.repo, expected, profile, manifest, inventory, saved, plan, identity)
    need(isinstance(expected["artifact_id"], str) and expected["artifact_id"].isdigit()
         and int(expected["artifact_id"]) > 0, "External GitHub artifact identifier missing")
    need(expected["artifact_name"] == "collared-area-degree-check-63e3-" + producer["GITHUB_RUN_ID"]
         + "-" + producer["GITHUB_RUN_ATTEMPT"], "Artifact name/run/attempt binding")
    if args.compiler:
        need(file_sha(args.compiler) == identity["compiler_sha256"], "Optional independently supplied compiler binary hash")
    records, borrowed, outputs, parts, remote = inspect_receipts(saved, inventory, expected, plan, identity)
    public, declarations, origins, total = inspect_audit(saved, pins)
    recomputed_hosted = {
        "schema": "collared-area-degree-independent-evidence-verification-63e3/v1",
        "source_commit": manifest["source_commit"], "pr_head_sha": producer["PR_HEAD_SHA"],
        "integration_base_sha": producer["CHECKED_BASE_SHA"], "run_id": producer["GITHUB_RUN_ID"],
        "run_attempt": producer["GITHUB_RUN_ATTEMPT"], "build_status": GOOD,
        "archive_sha256": expected["archive_sha256"], "archive_files": len(inventory) + 1,
        "source_files_checked_against_git": len(SOURCES), "compiler_sha256": identity["compiler_sha256"],
        "fresh_roots": len(records), "strict_inputs_stable": True, "inherited_inputs_stable": True,
        "owned_output_files": len(outputs), "output_parts_by_module": parts,
        "audit_modules": len(origins), "required_public_heads": len(public),
        "audit_declarations": len(declarations), "audit_private": total["private"], "audit_exported": total["exported"],
        "recursive_axioms": sorted(total["distinct_axioms"]), "borrowed_dependency_bytes_rehashed": False,
        "borrowed_receipts_crosslinked": True, "borrowed_inventory_files": len(borrowed),
        "verifier_sha256": sha(saved["source/" + HOSTED_VERIFIER]),
        "acceptance": "evidence-bytes-and-audit-consistency-only; independent-original-contract-review-required"}
    if hosted is not None:
        need(hosted == recomputed_hosted, "Hosted verification receipt differs from independent recomputation")
    progress.update(status="byte-receipt-transcript-consistency-passed", producer=producer,
                    reviewed_source_profile=args.profile, source_sha256=profile["source_sha256"],
                    compiler_binary_independently_rehashed=bool(args.compiler), remote_paths=remote,
                    recomputed_hosted_verification=recomputed_hosted,
                    hosted_receipt_present=hosted is not None,
                    limits=["No Lean proof replay or action/mathematical acceptance.",
                            "External producer and archive pins still require independent GitHub provenance review.",
                            "Omitted borrowed/external dependency bytes are not independently rehashed.",
                            "Gate path and unchanged copying recipe are bound; actual executed overlay bytes are not separately archived.",
                            "Full elaborated public types and original material contracts still require human review."])
    return public, declarations, origins


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, type=Path, help="Original untouched ZIP or inner tar.gz")
    parser.add_argument("--expected", required=True, type=Path, help="Independent external run/compiler/archive pins")
    parser.add_argument("--source-pins", required=True, type=Path, help="Independent reviewed source hashes and fixed public heads")
    parser.add_argument("--profile", required=True, help="Explicit exact reviewed source profile")
    parser.add_argument("--repo", required=True, type=Path, help="Local repository already containing required Git objects")
    parser.add_argument("--out", required=True, type=Path, help="New scratch output directory; never overwritten")
    parser.add_argument("--manifest", type=Path, help="Optional external manifest; if ZIP, must agree byte for byte")
    parser.add_argument("--checksum", type=Path, help="Optional external evidence.sha256 receipt")
    parser.add_argument("--hosted-verification", type=Path, help="Required success receipt when not already in ZIP")
    parser.add_argument("--compiler", type=Path, help="Optional independently obtained matching compiler; hash only, never execute")
    args = parser.parse_args()
    # Refuse to replace an earlier review and never write inside the proof checkout.
    out, repo = args.out.resolve(), args.repo.resolve()
    if out.is_relative_to(repo):
        parser.error("The independent review output must be outside the repository")
    try:
        out.mkdir(parents=True, exist_ok=False)
    except FileExistsError:
        parser.error("Output directory already exists; choose a fresh review directory")
    result = {"schema": "collared-area-degree-offline-byte-review/v1", "status": "rejected-or-incomplete",
              "acceptance": "none", "reader_sha256": file_sha(__file__), "lean_executed": False,
              "archived_code_executed": False, "archive_members_extracted_to_paths": False,
              "reviewed_source_profile": args.profile}
    exit_code = 1
    try:
        expected_raw, pins_raw = args.expected.read_bytes(), args.source_pins.read_bytes()
        result.update(expectations_sha256=sha(expected_raw), reviewed_pins_sha256=sha(pins_raw))
        expected, pins = decode(expected_raw, "external expectations"), decode(pins_raw, "reviewed source pins")
        need(expected["schema"] == "collared-area-degree-offline-expectations/v1", "External expectations schema")
        need(pins["schema"] == "collared-area-degree-reviewed-source-pins/v1", "External reviewed pins schema")
        result.update(external_artifact_id=expected.get("artifact_id"), external_artifact_name=expected.get("artifact_name"))
        public, declarations, origins = check_packet(args, expected, pins, result)
        write_json(out / "public-types.json", [public[name] for name in sorted(public)])
        write_json(out / "actual-origin-declarations.json", [declarations[name] for name in sorted(declarations)])
        write_json(out / "origin-summaries.json", [origins[name] for name in sorted(origins)])
        lines = ["# Exact elaborated public types for independent contract review", "",
                 "Byte/receipt consistency does not certify the mathematical contract or grant action acceptance.", "",
                 "Source profile: `" + args.profile + "`.", ""]
        for name in sorted(public):
            row = public[name]
            lines.extend(["## " + name, "", "Owner: `" + row["module"] + "`; kind: `" + row["kind"]
                          + "`; type fingerprint: `" + str(row["type_fingerprint"]) + "`.", "",
                          "Universe parameters: `" + ", ".join(row["level_parameters"]) + "`.", "",
                          "```lean", row["type"], "```", ""])
        (out / "public-types.md").write_text("\n".join(lines), encoding="utf-8")
        result["derived_review_files"] = {p.name: file_sha(p) for p in sorted(out.iterdir()) if p.is_file()}
        exit_code = 0
    except (Rejected, KeyError, TypeError, ValueError, OSError, UnicodeError, EOFError,
            tarfile.TarError, zipfile.BadZipFile, subprocess.SubprocessError) as error:
        result.update(status="rejected-or-incomplete", error=str(error), exception_type=type(error).__name__)
    write_json(out / "review.json", result)
    print(json.dumps(result, sort_keys=True, ensure_ascii=False))
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
