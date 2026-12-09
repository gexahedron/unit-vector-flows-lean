#!/usr/bin/env python3
"""Independent ORIGINAL-byte receiver for the exact disc physical-equation lane.

This is a new implementation after executor loss, not byte-continuous with the
unaccepted 08b90 development receiver. It accepts only the independently pinned
warm-helper/DAG profile. It never compiles Lean, chooses source expectations from
producer conclusions, reconstructs missing input bodies, or changes math status.
The original ZIP/tar inventory is streamed. Only original receipts/logs, exact
Git source closure, and the independent review are retained. The immutable
native checker attests before/after input stability; this is not a second run.
"""
from __future__ import annotations
import argparse
from collections import Counter
import contextlib
import gzip
import hashlib
import io
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import struct
import subprocess
import sys
import tempfile
import zipfile

SCHEMA = "jain-lean-checkpoint-v1"
EXPECT_SCHEMA = "disc-physical-equation-independent-expectations-1da18/v2"
RESULT_SCHEMA = "disc-physical-equation-original-checkpoint-review-1da18/v2"
INPUT_SCHEMA = "disc-physical-equation-original-input-bodies-1da18/v1"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/disc-physical-equation-20261209-1da18"
ACTION = "face-pregluing--disc-coherent-physical-equation"
INITIAL_REVIEW = "f5ae4461061a05d3c3dc7eb99e4c979bd2c10883"
PREFIX = "JainFirst.Unconditional.DiscPhysicalEquation."
CREDITED = "JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity"
OWNERS = {PREFIX + part for part in ("OrdinaryGeometry", "OrdinaryNative", "Ordinary", "Trine", "Consumer")} | {CREDITED}
AUDIT = PREFIX + "Audit"
ROOTS = OWNERS | {AUDIT}
HEADS = {
    PREFIX + "ordinary_tube_coefficient_domain": PREFIX + "OrdinaryGeometry",
    PREFIX + "ordinary_tube_coordinate_smooth": PREFIX + "OrdinaryGeometry",
    PREFIX + "ordinary_tube_background_smooth": PREFIX + "OrdinaryGeometry",
    PREFIX + "ordinary_tube_pair_geometry": PREFIX + "OrdinaryGeometry",
    PREFIX + "ordinary_native_zero_equation": PREFIX + "OrdinaryNative",
    PREFIX + "ordinary_regional_zero_equation": PREFIX + "Ordinary",
    PREFIX + "localS_regional_zero_equation": PREFIX + "Trine",
    PREFIX + "Consumer.original_ordinary_correction_maps_equation": PREFIX + "Consumer",
    PREFIX + "Consumer.original_trine_correction_maps_equation": PREFIX + "Consumer",
    PREFIX + "Consumer.original_empty_stage_zero_equation": PREFIX + "Consumer",
    "JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_regular": CREDITED,
}
WORKFLOW = ".github/workflows/lean-ci.yml"
WARM_WORKFLOW = ".github/workflows/disc-physical-equation-check-1da18.yml"
WARM_BRANCH = "codex/disc-physical-equation-check-20261209-1da18"
WARM_BASE = "codex/disc-finite-energy-check-20261209-400c"
MANIFEST = "ci/lean/contributions/disc-physical-equation-20261209-1da18.json"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
CONTROLS = ("tools/lean/ci.py", "tools/lean/lean_gate.py", WORKFLOW)
HOST = "/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean/proof"
STATE = HOST + "/.lean-ci"
COMPILER_PREFIX = "/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0"
COMPILER_HASH = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
COMPILER_VERSION = ("Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit "
                    "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)")
LAKE_VERSION = "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)"
SUFFIXES = {".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"}
INPUT_SUFFIXES = SUFFIXES | {".trace", ".hash"} | {s + ".hash" for s in SUFFIXES}
STD3 = {"propext", "Classical.choice", "Quot.sound"}
HASH = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
RUN_NAME = re.compile(r"runs/[0-9]{10,30}")
MAX_ZIP = 32 * 1024**3
MAX_TAR = 64 * 1024**3
MAX_MEMBER = 4 * 1024**3
MAX_JSON = 64 * 1024**2
MAX_LOG = 64 * 1024**2
MAX_RETAINED = 384 * 1024**2
MAX_FILES = 250000
MAX_PAX = 1024**2
BLOCK = 1024**2

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def file_hash(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def decode(data):
    require(len(data) <= MAX_JSON, "Oversize JSON document")
    try:
        return json.loads(data, object_pairs_hook=unique_object,
                          parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Nonfinite JSON: " + value)))
    except RecursionError as exc:
        raise ValueError("Excessively nested JSON") from exc

def integer(value, label, minimum=0):
    require(type(value) is int and value >= minimum, "Invalid " + label)
    return value

def number(value, label):
    require(type(value) in {int, float} and math.isfinite(value) and value >= 0, "Invalid " + label)
    return value

def read_small(path, limit=MAX_JSON):
    path = Path(path)
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= limit,
            "Missing, linked or oversize metadata: " + str(path))
    return path.read_bytes()

def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n")

def safe_name(name):
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name, "Unsafe relative path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name
            and name != "." and len(name.encode()) <= 4096, "Noncanonical relative path: " + name)
    return name

def absolute_name(name):
    require(isinstance(name, str) and name.startswith("/") and "\0" not in name and "\\" not in name
            and ".." not in PurePosixPath(name).parts and PurePosixPath(name).as_posix() == name,
            "Noncanonical original absolute path")
    return name

def hash_map(value, label):
    require(isinstance(value, dict) and len(value) <= MAX_FILES, "Invalid/unbounded " + label)
    for name, digest in value.items():
        require(isinstance(name, str) and isinstance(digest, str) and HASH.fullmatch(digest),
                "Malformed hash in " + label)
    return value

def indexed(rows, key, label):
    result = {}
    require(isinstance(rows, list) and len(rows) <= MAX_FILES, "Unbounded " + label)
    for row in rows:
        require(isinstance(row, dict) and isinstance(row.get(key), str) and row[key] not in result,
                "Invalid/duplicate " + label)
        result[row[key]] = row
    return result

def module_path(name):
    require(isinstance(name, str) and MODULE.fullmatch(name), "Invalid module")
    return name.replace(".", "/")

def identity(files):
    return {"schema": SCHEMA, "platform": "Linux", "architecture": "x86_64",
            "compiler_version": COMPILER_VERSION, "compiler_sha256": COMPILER_HASH,
            "lake_version": LAKE_VERSION,
            "configuration": {p: files[p]["sha256"] for p in CONFIGS}}

def abi_key(value):
    return sha(json.dumps(value, sort_keys=True).encode())[:32]

def load_expectations(path, expected_hash):
    require(HASH.fullmatch(expected_hash), "Expectations require an independently pinned SHA256")
    raw = read_small(path)
    require(sha(raw) == expected_hash, "Independent expected bundle hash differs")
    e = decode(raw)
    require(e["schema"] == EXPECT_SCHEMA and e["repository"] == REPOSITORY and e["branch"] == BRANCH
            and e["action"] == ACTION and e["pull_request"] == 139
            and e["initial_review_commit"] == INITIAL_REVIEW and COMMIT.fullmatch(e["reviewed_commit"])
            and e["type_encoding"] == DAG_SCHEMA, "Wrong independent source/scope/type expectations")
    require(e["roots"] == sorted(ROOTS) and e["origins"] == sorted(OWNERS) and e["audits"] == [AUDIT]
            and e["public_heads"] == {n: {"module": o, "kind": "theorem"} for n, o in HEADS.items()},
            "Seven roots/six origins/eleven public heads differ")
    required = {module_path(m) + ".lean" for m in ROOTS} | set(CONFIGS + CONTROLS) | {MANIFEST}
    require(set(e["files"]) == required, "Expected immutable file inventory differs")
    for path, row in e["files"].items():
        require(set(row) == {"sha256", "git_blob", "bytes"} and HASH.fullmatch(row["sha256"])
                and COMMIT.fullmatch(row["git_blob"]), "Invalid immutable file binding: " + path)
        integer(row["bytes"], "expected file byte count", 1)
    require(e["identity"] == identity(e["files"]) and set(e["direct_imports"]) == ROOTS,
            "Pinned compiler/configuration/import inventory differs")
    p, w = e["producer"], e["producer"]["workflow_file"]
    require(p["profile"] == "warm-pr" and p["head_branch"] == WARM_BRANCH and p["base_branch"] == WARM_BASE
            and p["pull_request"] == 140 and COMMIT.fullmatch(p["head_commit"])
            and w["path"] == WARM_WORKFLOW and w["commit"] == p["head_commit"]
            and HASH.fullmatch(w["sha256"]) and COMMIT.fullmatch(w["git_blob"]),
            "Wrong reviewed warm controller")
    integer(w["bytes"], "workflow bytes", 1)
    run = e["observed_run"]
    for field in ("run_id", "run_attempt", "job_id"):
        integer(run[field], "independently observed " + field, 1)
    require(COMMIT.fullmatch(run["workflow_merge_commit"]) and e["preserved_input_bodies"] is True,
            "Missing immutable workflow execution/input preservation binding")
    return e, raw

DAG_SCHEMA = "disc-physical-equation-expr-dag-1da18/v1"
MAX_TYPE_BYTES = 4 * 1024**2
MAX_DAG_NODES = 200000


def verify_type_dag(value, display_level_parameters=None):
    """Validate the complete closed constructor DAG; never expand its shared tree.

    Exact type identity comes from the independently reviewed encoder/strict Lean
    round trip and original compiler/log binding. This is a separate structural
    decoder, not a second Lean type checker or a substitute axiom audit.
    """
    require(isinstance(value, str) and 20 <= len(value.encode("utf-8")) <= MAX_TYPE_BYTES,
            "Missing/oversize complete expression DAG")
    try:
        payload = decode(value.encode("utf-8"))
    except RecursionError as exc:
        raise ValueError("Excessively nested expression-DAG JSON") from exc
    require(isinstance(payload, dict) and set(payload) == {
        "schema", "names", "levels", "expressions", "root", "universe_parameters"},
        "Expression-DAG top-level schema differs")
    require(payload["schema"] == DAG_SCHEMA, "Unknown complete-type encoding")
    names, levels, expressions = (payload[key] for key in ("names", "levels", "expressions"))
    require(all(isinstance(table, list) for table in (names, levels, expressions))
            and expressions and len(names) + len(levels) + len(expressions) <= MAX_DAG_NODES,
            "Missing/oversize expression-DAG tables")

    def index(value, bound, label):
        require(type(value) is int and 0 <= value < bound, "Invalid/backward-reference " + label)
        return value

    def natural(value, label):
        return integer(value, "expression-DAG natural " + label)

    def string(value, label):
        require(isinstance(value, str), "Invalid expression-DAG string " + label)
        value.encode("utf-8")  # reject lone surrogate code points, without normalization
        return value

    def fields(row, arities, label):
        require(isinstance(row, list) and row and isinstance(row[0], str)
                and row[0] in arities and len(row) == arities[row[0]],
                "Unknown/incomplete expression-DAG " + label + " constructor")
        return row[0]

    name_parents, seen_names = [], set()
    for i, row in enumerate(names):
        tag = fields(row, {"anonymous": 1, "str": 3, "num": 3}, "Name")
        if tag == "anonymous":
            parent, key = None, (tag,)
        else:
            parent = index(row[1], i, "Name parent")
            value = string(row[2], "Name component") if tag == "str" else natural(row[2], "Name component")
            key = (tag, parent, value)
        require(key not in seen_names, "Duplicate structural Name row")
        seen_names.add(key)
        name_parents.append(parent)

    universe_parameters = payload["universe_parameters"]
    require(isinstance(universe_parameters, list), "Missing exact universe-parameter Names")
    universe_ids = [index(n, len(names), "universe parameter") for n in universe_parameters]
    require(len(universe_ids) == len(set(universe_ids)), "Duplicate exact universe-parameter Name")
    if display_level_parameters is not None:
        require(isinstance(display_level_parameters, list)
                and len(display_level_parameters) == len(universe_ids)
                and all(isinstance(n, str) and n for n in display_level_parameters)
                and len(display_level_parameters) == len(set(display_level_parameters)),
                "Universe display inventory differs from exact Name inventory")
    universe_set = set(universe_ids)
    level_children, level_names, seen_levels = [], [], set()
    for i, row in enumerate(levels):
        tag = fields(row, {"zero": 1, "succ": 2, "max": 3, "imax": 3, "param": 2}, "Level")
        children, name = (), None
        if tag == "succ":
            children = (index(row[1], i, "successor level"),)
        elif tag in {"max", "imax"}:
            children = (index(row[1], i, "left level"), index(row[2], i, "right level"))
        elif tag == "param":
            name = index(row[1], len(names), "level parameter Name")
            require(name in universe_set, "Undeclared universe parameter in complete type")
        key = tuple(row)
        require(key not in seen_levels, "Duplicate structural Level row")
        seen_levels.add(key)
        level_children.append(children)
        level_names.append(name)

    arities = {"bvar": 2, "sort": 2, "const": 3, "app": 3, "lam": 5, "forallE": 5,
               "letE": 6, "litNat": 2, "litStr": 2, "proj": 4}
    binder_kinds = {"default", "implicit", "strictImplicit", "instImplicit"}
    expr_children, expr_levels, expr_names, loose_depth = [], [], [], []
    seen_expressions, constructor_counts = set(), Counter()
    for i, row in enumerate(expressions):
        tag = fields(row, arities, "Expr")
        children, us, ns, depth = (), (), (), 0
        if tag == "bvar":
            depth = natural(row[1], "bound-variable index") + 1
        elif tag == "sort":
            us = (index(row[1], len(levels), "sort level"),)
        elif tag == "const":
            ns = (index(row[1], len(names), "constant Name"),)
            require(isinstance(row[2], list) and len(row[2]) <= MAX_DAG_NODES,
                    "Invalid constant universe arguments")
            us = tuple(index(u, len(levels), "constant universe argument") for u in row[2])
        elif tag == "app":
            children = (index(row[1], i, "application function"), index(row[2], i, "application argument"))
            depth = max(loose_depth[c] for c in children)
        elif tag in {"lam", "forallE"}:
            ns = (index(row[1], len(names), "binder Name"),)
            children = (index(row[2], i, "binder domain"), index(row[3], i, "binder body"))
            require(isinstance(row[4], str) and row[4] in binder_kinds, "Invalid or omitted binder annotation")
            depth = max(loose_depth[children[0]], max(0, loose_depth[children[1]] - 1))
        elif tag == "letE":
            ns = (index(row[1], len(names), "let Name"),)
            children = (index(row[2], i, "let type"), index(row[3], i, "let value"),
                        index(row[4], i, "let body"))
            require(type(row[5]) is bool, "Invalid or omitted let nondep flag")
            depth = max(loose_depth[children[0]], loose_depth[children[1]],
                        max(0, loose_depth[children[2]] - 1))
        elif tag == "litNat":
            natural(row[1], "literal")
        elif tag == "litStr":
            string(row[1], "literal")
        elif tag == "proj":
            ns = (index(row[1], len(names), "projection structure Name"),)
            natural(row[2], "projection index")
            children = (index(row[3], i, "projection expression"),)
            depth = loose_depth[children[0]]
        key = (tag, row[1], tuple(row[2])) if tag == "const" else tuple(row)
        require(key not in seen_expressions, "Duplicate structural Expr row")
        seen_expressions.add(key)
        constructor_counts[tag] += 1
        expr_children.append(children)
        expr_levels.append(us)
        expr_names.append(ns)
        loose_depth.append(depth)

    root = index(payload["root"], len(expressions), "type root")
    require(root == len(expressions) - 1 and loose_depth[root] == 0,
            "Nonfinal or open complete type root")
    expr_seen, level_seen, name_seen = set(), set(), set()
    expr_pending, level_pending, name_pending = [root], [], list(universe_ids)
    while expr_pending:
        node = expr_pending.pop()
        if node in expr_seen:
            continue
        expr_seen.add(node)
        expr_pending.extend(expr_children[node])
        level_pending.extend(expr_levels[node])
        name_pending.extend(expr_names[node])
    while level_pending:
        node = level_pending.pop()
        if node in level_seen:
            continue
        level_seen.add(node)
        level_pending.extend(level_children[node])
        if level_names[node] is not None:
            name_pending.append(level_names[node])
    while name_pending:
        node = name_pending.pop()
        if node in name_seen:
            continue
        name_seen.add(node)
        if name_parents[node] is not None:
            name_pending.append(name_parents[node])
    require(len(expr_seen) == len(expressions) and len(level_seen) == len(levels)
            and len(name_seen) == len(names), "Unreachable or substituted expression-DAG data")

    binders, conclusion = [], root
    while expressions[conclusion][0] == "forallE":
        _, name, domain, body, kind = expressions[conclusion]
        binders.append({"name_node": name, "kind": kind, "type_node": domain})
        conclusion = body
    return {"schema": DAG_SCHEMA, "names": len(names), "levels": len(levels),
            "expressions": len(expressions), "root": root, "closed": True,
            "metadata_nodes": 0, "constructor_counts": dict(sorted(constructor_counts.items())),
            "universe_parameters": universe_ids,
            "outer_binders": binders, "conclusion_node": conclusion}


class BoundedHashReader:
    def __init__(self, stream, limit):
        self.stream, self.limit, self.count = stream, limit, 0
        self.hasher = hashlib.sha256()
    def read(self, size=-1):
        require(type(size) is int and 0 <= size <= BLOCK, "Unbounded stream read requested")
        data = self.stream.read(size)
        self.count += len(data)
        require(self.count <= self.limit, "Stream exceeds its independent byte bound")
        self.hasher.update(data)
        return data
    @property
    def digest(self):
        return self.hasher.hexdigest()

def exact(stream, count):
    require(0 <= count <= MAX_JSON, "Unbounded metadata/header read")
    result = bytearray()
    while len(result) < count:
        block = stream.read(min(BLOCK, count - len(result)))
        require(block, "Truncated original archive")
        result.extend(block)
    return bytes(result)

def tar_number(raw):
    require(raw and not (raw[0] & 0x80), "Unsupported binary tar number")
    digits = raw.strip(b" \0")
    require(not digits or all(c in b"01234567" for c in digits), "Invalid tar octal number")
    return int(digits or b"0", 8)

def tar_string(raw):
    raw, _, padding = raw.partition(b"\0")
    require(not padding.strip(b"\0"), "Nonzero tar field padding")
    return raw.decode("utf-8")

def pax_fields(raw):
    require(len(raw) <= MAX_PAX, "Oversize PAX metadata")
    result, offset = {}, 0
    allowed = {"path", "size", "mtime", "atime", "ctime", "uid", "gid", "uname", "gname"}
    while offset < len(raw):
        space = raw.find(b" ", offset, min(len(raw), offset + 24))
        require(space > offset and raw[offset:space].isdigit(), "Invalid PAX record length")
        count = int(raw[offset:space])
        require(count > space - offset + 2 and offset + count <= len(raw), "Invalid PAX record extent")
        entry = raw[space + 1:offset + count]
        require(entry.endswith(b"\n"), "Unterminated PAX record")
        key, separator, value = entry[:-1].partition(b"=")
        require(separator, "Missing PAX key separator")
        key, value = key.decode("utf-8"), value.decode("utf-8")
        require(key in allowed and key not in result and "\0" not in value, "Unknown/duplicate/sparse PAX metadata")
        result[key] = value
        offset += count
    return result

def stream_checkpoint(stream, directory, expected):
    inventory, sizes, retained, metadata, planned = {}, {}, {}, None, None
    retained_bytes, pending, ended, run = 0, None, False, None
    owned_members = set()
    directory = Path(directory)
    while True:
        header = exact(stream, 512)
        if header == b"\0" * 512:
            require(exact(stream, 512) == b"\0" * 512 and pending is None, "Missing tar end blocks")
            while True:
                data = stream.read(BLOCK)
                if not data:
                    break
                require(not data.strip(b"\0"), "Nonzero trailing tar data")
            ended = True
            break
        require(len(inventory) < MAX_FILES + 1, "Too many original tar members")
        require(tar_number(header[148:156]) == sum(header[:148]) + 8 * 32 + sum(header[156:]),
                "Tar header checksum differs")
        require(header[257:263] in {b"ustar\0", b"ustar "}, "Unsupported tar header dialect")
        name, prefix = tar_string(header[:100]), tar_string(header[345:500])
        if prefix:
            name = prefix + "/" + name
        size, kind = tar_number(header[124:136]), header[156:157]
        require(size <= MAX_MEMBER, "Oversize original tar member")
        if kind == b"x":
            require(pending is None and size <= MAX_PAX, "Repeated/oversize PAX header")
            pending = pax_fields(exact(stream, size))
            padding = (512 - size % 512) % 512
            require(not exact(stream, padding).strip(b"\0"), "Nonzero PAX padding")
            continue
        require(kind in {b"0", b"\0"} and not tar_string(header[157:257]),
                "Linked, sparse or nonregular original tar member")
        if pending is not None:
            name = pending.get("path", name)
            if "size" in pending:
                require(re.fullmatch(r"[0-9]+", pending["size"]), "Invalid PAX member size")
                size = int(pending["size"])
                require(size <= MAX_MEMBER, "Oversize PAX original member")
            pending = None
        safe_name(name)
        require(not any(ord(c) < 32 for c in name) and name not in inventory,
                "Duplicate/control-character original tar member")
        if metadata is None:
            require(name == "checkpoint.json" and size <= MAX_JSON, "Original metadata must be first and bounded")
            keep = True
        else:
            require(name in planned, "Uninventoried original tar member: " + name)
            keep = (name.startswith(run + "/logs/") and name.endswith(".log")) or (
                name.startswith(run + "/") and name.endswith(".json") and "/input-bodies/" not in name) or (
                name in owned_members)
        require(not keep or size <= MAX_LOG, "Oversize retained original evidence")
        hasher, content, remaining = hashlib.sha256(), bytearray(), size
        while remaining:
            block = stream.read(min(BLOCK, remaining))
            require(block, "Truncated original tar member: " + name)
            remaining -= len(block)
            hasher.update(block)
            if keep:
                content.extend(block)
        padding = (512 - size % 512) % 512
        require(not exact(stream, padding).strip(b"\0"), "Nonzero original member padding")
        digest = hasher.hexdigest()
        inventory[name], sizes[name] = digest, size
        if keep:
            retained_bytes += size
            require(retained_bytes <= MAX_RETAINED, "Retained evidence exceeds bounded packet size")
            target = directory / name
            target.parent.mkdir(parents=True, exist_ok=True)
            require(not target.exists(), "Receiver output already exists: " + str(target))
            target.write_bytes(content)
            retained[name] = str(target)
        if metadata is None:
            metadata = decode(bytes(content))
            require(set(metadata) == {"schema", "identity", "files_sha256", "created_unix",
                                      "acceptance", "source_commit", "producer"}
                    and metadata["schema"] == SCHEMA and metadata["identity"] == expected["identity"]
                    and metadata["source_commit"] == expected["reviewed_commit"]
                    and metadata["acceptance"] == "cache-and-progress-only", "Original checkpoint metadata differs")
            number(metadata["created_unix"], "checkpoint creation time")
            planned = hash_map(metadata["files_sha256"], "original checkpoint inventory")
            require(planned and "checkpoint.json" not in planned, "Empty/self-referential checkpoint inventory")
            runs = set()
            cache_prefix = "cache/" + abi_key(expected["identity"]) + "/"
            for member in planned:
                safe_name(member)
                if member.startswith("runs/"):
                    parts = member.split("/")
                    require(len(parts) >= 3 and RUN_NAME.fullmatch("/".join(parts[:2])), "Invalid native run member")
                    runs.add("/".join(parts[:2]))
                else:
                    require(member.startswith(cache_prefix), "Foreign namespace/ABI in original checkpoint")
            require(len(runs) == 1, "Checkpoint must contain exactly the original latest run")
            run = runs.pop()
            owned_members = {run + "/strict/" + module_path(m) + s for m in ROOTS for s in SUFFIXES}
        else:
            require(digest == planned[name], "Original member hash differs: " + name)
    require(ended and stream.count % 512 == 0 and metadata is not None
            and set(inventory) == set(planned) | {"checkpoint.json"},
            "Original checkpoint inventory is incomplete")
    return {"metadata": metadata, "metadata_sha256": inventory["checkpoint.json"],
            "inventory": inventory, "sizes": sizes, "retained": retained,
            "run": run, "tar_sha256": stream.digest, "tar_bytes": stream.count}

def zip_preflight(stream, size):
    require(22 <= size <= MAX_ZIP, "Original ZIP exceeds independent bound")
    stream.seek(max(0, size - 65557))
    tail = stream.read(min(size, 65557))
    marker = tail.rfind(b"PK\x05\x06")
    require(marker >= 0 and marker + 22 <= len(tail), "Missing ZIP end directory")
    end = struct.unpack("<4s4H2LH", tail[marker:marker + 22])
    _, disk, start_disk, disk_count, count, directory_bytes, directory_offset, comment = end
    end_position = size - len(tail) + marker
    require(end_position + 22 + comment == size and disk == start_disk == 0, "Split or trailing-data ZIP")
    directory_end = end_position
    stream.seek(max(0, end_position - 20))
    locator = stream.read(20)
    if locator.startswith(b"PK\x06\x07"):
        _, zip64_disk, position, disks = struct.unpack("<4sLQL", locator)
        require(zip64_disk == 0 and disks == 1 and 0 <= position < end_position - 20, "Invalid ZIP64 locator")
        stream.seek(position)
        raw = stream.read(56)
        require(len(raw) == 56, "Truncated ZIP64 end record")
        fields = struct.unpack("<4sQ2H2L4Q", raw)
        sig, extra, _, _, disk64, start64, on_disk64, count64, bytes64, offset64 = fields
        require(sig == b"PK\x06\x06" and 44 <= extra <= 4096 and position + 12 + extra == end_position - 20
                and disk64 == start64 == 0 and on_disk64 == count64 == 2, "Unbounded/invalid ZIP64 directory")
        require(count in {2, 0xffff} and disk_count in {2, 0xffff}
                and directory_bytes in {bytes64, 0xffffffff} and directory_offset in {offset64, 0xffffffff},
                "ZIP/ZIP64 directory disagreement")
        directory_bytes, directory_offset, directory_end = bytes64, offset64, position
    else:
        require(disk_count == count == 2, "Original ZIP must have exactly two entries")
    require(0 < directory_bytes <= 128 * 1024 and directory_offset >= 0
            and directory_offset + directory_bytes == directory_end, "Unbounded/incorrect ZIP directory extent")

def receive_archive(path, directory, expected, provider=None):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "Original ZIP is absent or linked")
    size = path.stat().st_size
    require(22 <= size <= MAX_ZIP, "Original ZIP exceeds independent bound before hashing")
    zip_hash = file_hash(path)
    if provider is not None:
        require(size == provider["original_zip_bytes"] and zip_hash == provider["original_zip_sha256"],
                "Original ZIP differs from independently fetched provider before decompression")
    with path.open("rb") as stream:
        zip_preflight(stream, size)
        stream.seek(0)
        with zipfile.ZipFile(stream) as archive:
            members = archive.infolist()
            require(len(members) == 2 and {m.filename for m in members} == {"checkpoint.tar.gz", "checkpoint.sha256"},
                    "Original ZIP member inventory differs")
            for m in members:
                require(not m.is_dir() and not (m.flag_bits & 1)
                        and m.compress_type in {zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED}
                        and 0 <= m.compress_size <= size
                        and 0 <= m.file_size <= MAX_ZIP
                        and ((m.external_attr >> 16) & 0o170000) != 0o120000,
                        "Encrypted/linked/unbounded ZIP member")
            checksum_info = archive.getinfo("checkpoint.sha256")
            require(checksum_info.file_size <= 256, "Oversize original checksum member")
            checksum = archive.read(checksum_info)
            match = re.fullmatch(rb"([0-9a-f]{64})[ \t]+(?:\*| )?checkpoint\.tar\.gz\r?\n?", checksum)
            require(match is not None, "Invalid original checkpoint checksum file")
            compressed_info = archive.getinfo("checkpoint.tar.gz")
            with archive.open(compressed_info) as zipped:
                compressed = BoundedHashReader(zipped, MAX_ZIP)
                with gzip.GzipFile(fileobj=compressed, mode="rb") as gz:
                    result = stream_checkpoint(BoundedHashReader(gz, MAX_TAR), directory, expected)
                while compressed.read(BLOCK):
                    pass
                require(compressed.count == compressed_info.file_size and compressed.digest == match[1].decode(),
                        "Original gzip checksum/size differs")
                result.update(gzip_sha256=compressed.digest, gzip_bytes=compressed.count)
    require(path.stat().st_size == size and file_hash(path) == zip_hash, "Original ZIP changed during reception")
    result.update(zip_sha256=zip_hash, zip_bytes=size)
    return result

def lean_imports(data):
    result, depth = [], 0
    for original in data.decode("utf-8").splitlines():
        chars, i = [], 0
        while i < len(original):
            if original.startswith("/-", i):
                depth += 1
                chars.append(" ")
                i += 2
            elif depth and original.startswith("-/", i):
                depth -= 1
                chars.append(" ")
                i += 2
            elif not depth and original.startswith("--", i):
                break
            else:
                if not depth:
                    chars.append(original[i])
                i += 1
        line = "".join(chars).strip()
        if not line or line in {"module", "prelude"}:
            continue
        match = re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.' ]+)", line)
        if not match:
            require(not re.match(r"(?:(?:public|meta)\s+)*import\b", line), "Unsupported literal Lean import")
            return sorted(set(result))
        result.extend(match[1].split())
    require(depth == 0, "Unterminated Lean import-header comment")
    return sorted(set(result))

class GitObjects:
    """Immutable raw Git objects; no replace refs, lazy network fetches, or worktree reads."""
    def __init__(self, repo):
        env = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
        self.process = subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        stderr=subprocess.PIPE, env=env)
        self.total = 0
    def read(self, selector, kind):
        require("\n" not in selector and "\0" not in selector, "Unsafe Git selector")
        self.process.stdin.write((selector + "\n").encode())
        self.process.stdin.flush()
        header = self.process.stdout.readline(4096)
        fields = header.rstrip(b"\n").split(b" ")
        require(len(fields) == 3 and COMMIT.fullmatch(fields[0].decode()) and fields[1].decode() == kind,
                "Missing/wrong immutable Git object: " + selector)
        size = int(fields[2])
        require(0 <= size <= 16 * 1024**2, "Unbounded immutable Git object")
        self.total += size
        require(self.total <= 512 * 1024**2, "Unbounded project source closure")
        data = exact(self.process.stdout, size)
        require(exact(self.process.stdout, 1) == b"\n", "Truncated Git batch object")
        digest = hashlib.sha1(kind.encode() + b" " + str(size).encode() + b"\0" + data).hexdigest()
        require(digest == fields[0].decode(), "Git object content hash differs")
        if COMMIT.fullmatch(selector):
            require(digest == selector, "Wrong explicit Git object")
        return data, digest
    def close(self):
        if self.process.poll() is None:
            self.process.stdin.close()
            self.process.wait(timeout=10)
        require(self.process.returncode == 0, "Git immutable object reader failed")

def verify_sources(repo, expected, directory):
    proof = expected["reviewed_commit"]
    controller = expected["producer"]["head_commit"]
    merge = expected["observed_run"]["workflow_merge_commit"]
    git, contents, closure = GitObjects(repo), {}, {}
    try:
        commits = {}
        for commit in {proof, controller, merge}:
            raw, _ = git.read(commit, "commit")
            headers = raw.split(b"\n\n", 1)[0].splitlines()
            parents = [line[7:].decode() for line in headers if line.startswith(b"parent ")]
            require(all(COMMIT.fullmatch(p) for p in parents), "Invalid raw Git commit parents")
            commits[commit] = {"sha256": sha(raw), "parents": parents}
        require(len(commits[merge]["parents"]) == 2 and commits[merge]["parents"][1] == controller,
                "Workflow execution is not the reviewed controller merge")
        for path, binding in expected["files"].items():
            data, blob = git.read(proof + ":" + path, "blob")
            require(blob == binding["git_blob"] and len(data) == binding["bytes"]
                    and sha(data) == binding["sha256"], "Immutable source/config/helper differs: " + path)
            contents[path] = data
        wf = expected["producer"]["workflow_file"]
        source_workflow, blob = git.read(controller + ":" + WARM_WORKFLOW, "blob")
        require(blob == wf["git_blob"] and sha(source_workflow) == wf["sha256"]
                and len(source_workflow) == wf["bytes"], "Immutable controller workflow differs")
        execution_workflow, _ = git.read(merge + ":" + WARM_WORKFLOW, "blob")
        require(execution_workflow == source_workflow, "Executed workflow differs from reviewed controller")
        text = source_workflow.decode()
        require(text.count(proof) == 2 and "python3 tools/lean/ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 7000 --fresh" in text
                and "python3 tools/lean/ci.py plan --contribution" in text
                and INPUT_SCHEMA in text and "git diff --exit-code -- JainFirst lean-toolchain" in text,
                "Reviewed workflow lost exact proof/fresh/input-preservation/source checks")
        manifest = decode(contents[MANIFEST])
        require(set(manifest) == {"action", "roots", "audits"} and manifest["action"] == ACTION
                and len(manifest["roots"]) == 6 and set(manifest["roots"]) == OWNERS
                and manifest["audits"] == [AUDIT], "Immutable contribution manifest differs")
        lock = decode(contents["lake-manifest.json"])
        packages = {}
        for package in lock["packages"]:
            require(package["name"] not in packages and package["type"] == "git"
                    and COMMIT.fullmatch(package["rev"]), "Unpinned/duplicate locked package")
            packages[package["name"]] = {"url": package["url"], "revision": package["rev"]}
        pending = list(sorted(ROOTS))
        while pending:
            module = pending.pop()
            if module in closure:
                continue
            path = module_path(module) + ".lean"
            if path in contents:
                data = contents[path]
                blob = expected["files"][path]["git_blob"]
            else:
                data, blob = git.read(proof + ":" + path, "blob")
            imports = lean_imports(data)
            closure[module] = {"path": path, "sha256": sha(data), "git_blob": blob,
                               "bytes": len(data), "imports": imports}
            if module in ROOTS:
                require(imports == expected["direct_imports"][module], "Independently read import header differs")
            pending.extend(m for m in imports if m == "JainFirst" or m.startswith("JainFirst."))
            target = Path(directory) / "source" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        for path, data in contents.items():
            target = Path(directory) / "source" / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        workflow_target = Path(directory) / "independent-provenance" / "executed-workflow.yml"
        workflow_target.parent.mkdir(parents=True, exist_ok=True)
        workflow_target.write_bytes(source_workflow)
        return {"commits": commits, "closure": closure, "packages": packages,
                "audit_source": contents[module_path(AUDIT) + ".lean"]}
    finally:
        git.close()

def logged_value(log, key, expected_value):
    matches = re.findall(r"(?m)^[^\n]*\s" + re.escape(key) + r": ([^\r\n]+)$", log)
    require(matches and set(v.strip() for v in matches) == {expected_value},
            "Original job log source/execution binding differs: " + key)

def verify_provider(artifact, run, jobs, log_bytes, expected):
    observe, producer = expected["observed_run"], expected["producer"]
    rid, attempt, jid = (observe[k] for k in ("run_id", "run_attempt", "job_id"))
    controller, merge = producer["head_commit"], observe["workflow_merge_commit"]
    require(run["id"] == rid and run["run_attempt"] == attempt and run["head_sha"] == controller
            and run["head_branch"] == WARM_BRANCH and run["event"] == "pull_request"
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["repository"]["full_name"] == REPOSITORY
            and run["head_repository"]["full_name"] == REPOSITORY
            and run["path"].split("@", 1)[0] == WARM_WORKFLOW,
            "Original workflow run identity/status differs")
    prs = run["pull_requests"]
    require(isinstance(prs, list) and len(prs) == 1 and prs[0]["number"] == 140
            and prs[0]["head"]["ref"] == WARM_BRANCH and prs[0]["base"]["ref"] == WARM_BASE,
            "Original run PR selection differs")
    # GitHub refreshes nested PR head/base objects; their current SHAs are not historical execution identity.
    require(artifact["name"] == f"disc-physical-equation-checkpoint-1da18-{rid}-{attempt}"
            and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == rid
            and artifact["workflow_run"]["head_sha"] == controller
            and artifact["workflow_run"]["head_branch"] == WARM_BRANCH,
            "Original provider artifact is from a different run/controller")
    integer(artifact["id"], "original artifact ID", 1)
    integer(artifact["size_in_bytes"], "original ZIP provider byte count", 1)
    digest = artifact["digest"]
    require(isinstance(digest, str) and digest.startswith("sha256:") and HASH.fullmatch(digest[7:]),
            "Provider lacks original ZIP SHA256")
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Incomplete/extra original jobs inventory")
    job = jobs["jobs"][0]
    require(job["id"] == jid and job["run_id"] == rid and job["name"] == "check"
            and job["status"] == "completed" and job["conclusion"] == "success"
            and job.get("run_attempt", attempt) == attempt and job.get("head_sha", controller) == controller,
            "Original job identity/status differs")
    steps = indexed(job["steps"], "name", "original workflow step")
    required = [
        "Check out the immutable reviewed proof", "Install the pinned Lean toolchain",
        "Bind source, compiler and cache ABI", "Restore the exact reviewed dependency cache",
        "Restore locked packages and the official mathlib cache", "Plan the single original action",
        "Run the unchanged common build and every fresh root", "Recheck immutable tracked source after compilation",
        "Preserve the original fresh evidence and exact source", "Upload the original fresh proof evidence",
        "Package the original common checkpoint", "Upload the original complete checkpoint"]
    for name in required:
        require(name in steps and steps[name]["status"] == "completed" and steps[name]["conclusion"] == "success",
                "Required original workflow step failed/missing: " + name)
    fallback = "Restore the original reviewed checkpoint when the cache was evicted"
    require(fallback in steps and steps[fallback]["status"] == "completed"
            and steps[fallback]["conclusion"] in {"success", "skipped"}, "Original cache restoration fallback failed")
    require(len(log_bytes) <= MAX_LOG, "Original job log is oversized")
    log = log_bytes.decode("utf-8")
    require("\0" not in log, "NUL in original job log")
    for key, value in {
        "PROOF_SHA": expected["reviewed_commit"], "CONTROL_SHA": controller, "WORKFLOW_SHA": merge,
        "WORKFLOW_REF": REPOSITORY + "/" + WARM_WORKFLOW + "@refs/pull/140/merge",
    }.items():
        logged_value(log, key, value)
    return {"artifact_id": artifact["id"], "run_id": rid, "run_attempt": attempt, "job_id": jid,
            "controller_commit": controller, "workflow_merge_commit": merge,
            "original_zip_sha256": digest[7:], "original_zip_bytes": artifact["size_in_bytes"],
            "live_pr_nested_head": prs[0]["head"].get("sha"),
            "live_pr_nested_base": prs[0]["base"].get("sha"),
            "job_log_sha256": sha(log_bytes), "cache_fallback": steps[fallback]["conclusion"]}

def verify_pack_binding(packet, provider, expected, job_log):
    require(packet["zip_sha256"] == provider["original_zip_sha256"]
            and packet["zip_bytes"] == provider["original_zip_bytes"], "Original ZIP differs from provider digest/size")
    env = packet["metadata"]["producer"]
    require(env == {
        "GITHUB_REPOSITORY": REPOSITORY,
        "GITHUB_RUN_ID": str(provider["run_id"]), "GITHUB_RUN_ATTEMPT": str(provider["run_attempt"]),
        "GITHUB_WORKFLOW_SHA": provider["workflow_merge_commit"], "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_SHA": provider["workflow_merge_commit"]}, "Original checkpoint producer environment differs")
    packets = []
    for line in job_log.decode().splitlines():
        start = line.find('{"archive":')
        if start < 0:
            continue
        with contextlib.suppress(ValueError, json.JSONDecodeError):
            item = decode(line[start:])
            if isinstance(item, dict) and item.get("archive") == STATE + "/checkpoint.tar.gz":
                packets.append(item)
    require(len(packets) == 1, "Missing/ambiguous original common pack log record")
    require(packets[0] == {"archive": STATE + "/checkpoint.tar.gz", "sha256": packet["gzip_sha256"],
                           "bytes": packet["gzip_bytes"], "files": len(packet["inventory"]) - 1},
            "Original common pack log differs from actual received archive")

def audit_scope(source):
    text = source.decode("utf-8")
    match = re.search(r"let owners : Array Name := #\[(.*?)\]\s*let required", text, re.S)
    require(match is not None, "Missing immutable actual-origin declaration")
    owners = re.findall(r"\x60([A-Za-z0-9_.]+)", match[1])
    require(len(owners) == 6 and set(owners) == OWNERS, "Immutable audit origin scope differs")
    block = text.split("let required : Array (Name × Name × String) := #[", 1)[1].split(
        "unless owners.size == 6 && required.size == 11 do", 1)[0]
    rows = re.findall(r'\(\x60([A-Za-z0-9_.]+),\s*\x60([A-Za-z0-9_.]+),\s*"(theorem)"\)', block)
    require(len(rows) == 11 and {name: owner for name, owner, _ in rows} == HEADS,
            "Immutable audit public-head scope differs")
    for owner in OWNERS:
        require("public import " + owner + "\n" in text and "import all " + owner + "\n" in text,
                "Actual origin lacks public/private import")
    for token in (
        "info.type.hasMVar", "info.type.hasFVar", "info.type.hasLooseBVars",
        "fullEnv.constants.fold", "fullEnv.getModuleIdxFor? name", "collectAxioms name",
        "env.setExporting false", "env.setExporting true", "ExprStructMap",
        "Expr.equal decoded expression", "decodedParameters == parameters",
        "DiscPhysicalEquationTypeDag.checkedEncoding info.type info.levelParams",
        '("type_roundtrip", toJson true)', DAG_SCHEMA):
        require(token in text, "Immutable audited completeness mechanism missing: " + token)

def axiom_set(value, label):
    require(isinstance(value, list) and all(isinstance(n, str) for n in value)
            and len(value) == len(set(value)) and set(value) <= STD3, "Unexpected recursive axiom: " + label)
    return set(value)

def verify_audit(data, source):
    audit_scope(source)
    require(len(data) <= MAX_LOG, "Oversize original Audit log")
    parsed = {kind: [] for kind in ("PUBLIC", "AXIOMS", "ORIGIN", "TOTAL")}
    marker, text = "DISC_PHYSICAL_EQUATION_", data.decode("utf-8")
    require("\0" not in text, "NUL in original Audit log")
    for line in text.splitlines():
        if marker not in line:
            continue
        require(line.count(marker) == 1, "Repeated audit marker")
        kind, separator, body = line.split(marker, 1)[1].partition(" ")
        require(separator and kind in parsed, "Unknown/truncated original audit record")
        parsed[kind].append(decode(body))
    public = indexed(parsed["PUBLIC"], "name", "public type")
    declarations = indexed(parsed["AXIOMS"], "name", "actual-origin declaration")
    origins = indexed(parsed["ORIGIN"], "module", "actual origin")
    require(set(public) == set(HEADS) and set(origins) == OWNERS and len(parsed["TOTAL"]) == 1
            and len(declarations) == 75, "Missing/extra original audit inventory")
    observed = set()
    for name, row in declarations.items():
        require(set(row) == {"name", "module", "kind", "private", "exported", "required_public",
                             "type_fingerprint", "axioms"}, "Declaration audit schema differs")
        require(row["module"] in OWNERS and all(type(row[k]) is bool for k in ("private", "exported", "required_public"))
                and row["private"] == name.startswith("_private."), "Origin/private/export flags differ")
        require(row["kind"] in {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"},
                "New owned axiom or unknown declaration kind")
        require(integer(row["type_fingerprint"], "type fingerprint") < 2**64, "Oversize structural fingerprint")
        require(row["required_public"] == (name in HEADS), "Required-public declaration flag differs")
        observed |= axiom_set(row["axioms"], name)
        if name in HEADS:
            require(row["module"] == HEADS[name] and row["kind"] == "theorem"
                    and row["exported"] and not row["private"], "Required theorem owner/kind/export differs")
    require(set(HEADS) <= declarations.keys(), "Public heads absent from exhaustive origin inventory")
    structures = {}
    for name, row in public.items():
        require(set(row) == {"name", "module", "kind", "level_parameters", "type_fingerprint",
                             "type_encoding", "type_roundtrip", "type"}, "Complete DAG public-row schema differs")
        require(row["module"] == HEADS[name] and row["kind"] == "theorem"
                and integer(row["type_fingerprint"], "public type fingerprint") == declarations[name]["type_fingerprint"]
                and row["type_encoding"] == DAG_SCHEMA and row["type_roundtrip"] is True,
                "Public type/strict roundtrip/exhaustive declaration disagree")
        require(row["level_parameters"] == [], "Original monomorphic public universe parameters changed")
        structures[name] = verify_type_dag(row["type"], row["level_parameters"])
    count_fields = ("declarations", "private", "exported", "required_public", "required_theorems",
                    "required_definitions", "required_inductives")
    for owner, origin in origins.items():
        require(set(origin) == {"module", "distinct_axioms", *count_fields}, "Origin audit summary schema differs")
        rows = [r for r in declarations.values() if r["module"] == owner]
        require(rows, "Empty actual origin")
        required = sum(o == owner for o in HEADS.values())
        counts = {"declarations": len(rows), "private": sum(r["private"] for r in rows),
                  "exported": sum(r["exported"] for r in rows), "required_public": required,
                  "required_theorems": required, "required_definitions": 0, "required_inductives": 0}
        for field in count_fields:
            require(integer(origin[field], "origin count") == counts[field], "Actual-origin count differs")
        require(axiom_set(origin["distinct_axioms"], owner) == set().union(*(set(r["axioms"]) for r in rows)),
                "Actual-origin axiom union differs")
    total = parsed["TOTAL"][0]
    require(set(total) == {"modules", "allowed_axioms", "distinct_axioms", *count_fields}
            and integer(total["modules"], "total origins") == 6
            and axiom_set(total["allowed_axioms"], "allowed axioms") == STD3
            and axiom_set(total["distinct_axioms"], "observed axioms") == observed, "Exhaustive audit total differs")
    for field in count_fields:
        require(integer(total[field], "total count") == sum(r[field] for r in origins.values()), "Audit aggregate count differs")
    return {"summary": total, "origins": origins, "declarations": declarations, "public": public,
            "structures": structures, "public_type_sha256": {n: sha(r["type"].encode()) for n, r in public.items()}}

def imported_module(path, native_run, packages):
    absolute_name(path)
    strict = native_run + "/strict/"
    compiler = COMPILER_PREFIX + "/lib/lean/"
    if path.startswith(strict):
        category, logical = "project", path[len(strict):]
    elif path.startswith(compiler):
        category, logical = "toolchain", path[len(compiler):]
    else:
        match = re.fullmatch(re.escape(HOST) + r"/\.lake/packages/([^/]+)/\.lake/build/lib/lean/(.+)", path)
        require(match is not None and match[1] in packages, "Unexpected/old project imported namespace: " + path)
        category, logical = "package:" + match[1], match[2]
    safe_name(logical)
    suffix = next((s for s in sorted(INPUT_SUFFIXES, key=len, reverse=True) if logical.endswith(s)), None)
    require(suffix is not None, "Unrecognized actual imported companion: " + path)
    module = logical[:-len(suffix)].replace("/", ".")
    module_path(module)
    return category, module, suffix, logical

def verify_native(packet, expected, sources):
    run, inventory, sizes = packet["run"], packet["inventory"], packet["sizes"]
    native_run = STATE + "/" + run
    def raw(relative):
        name = run + "/" + relative
        require(name in packet["retained"], "Missing original native receipt/log: " + name)
        data = read_small(packet["retained"][name], MAX_LOG)
        require(sha(data) == inventory[name], "Retained original native bytes changed")
        return data
    plan, summary = decode(raw("plan.json")), decode(raw("summary.json"))
    root_sources = {m: expected["files"][module_path(m) + ".lean"]["sha256"] for m in ROOTS}
    expected_plan = {"schema": SCHEMA, "action": ACTION, "base": None, "comparison_base": None,
                     "source_commit": expected["reviewed_commit"], "roots": sorted(ROOTS), "audits": [AUDIT],
                     "whole_project": False, "source_sha256": root_sources, "changed_paths": []}
    require(plan == expected_plan, "Original warm plan/source bindings differ")
    require(set(summary) == {"schema", "identity", "plan", "started_unix", "status", "acceptance",
                            "finished_unix", "elapsed_seconds", "exit_code"}
            and summary["schema"] == SCHEMA and summary["identity"] == expected["identity"]
            and summary["plan"] == plan and summary["status"] == "strict-roots-passed-review-required"
            and summary["acceptance"] == "none" and type(summary["exit_code"]) is int and summary["exit_code"] == 0,
            "Original native summary is not the successful exact fresh run")
    start, finish, elapsed = (number(summary[k], "native summary " + k)
                              for k in ("started_unix", "finished_unix", "elapsed_seconds"))
    require(start <= finish and abs(finish - start - elapsed) < 2
            and packet["metadata"]["created_unix"] >= finish, "Incoherent original native timing")
    results = decode(raw("strict-results.json"))
    require(set(results) == {"records", "audits", "acceptance"} and results["audits"] == [AUDIT]
            and results["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Original strict-results schema/disclaimer differs")
    records = results["records"]
    require(isinstance(records, list) and len(records) == 7
            and set(indexed(records, "module", "fresh root")) == ROOTS, "Seven original fresh roots missing/duplicated")
    inherited = decode(raw("strict-inherited.json"))
    require(set(inherited) == {"owned_roots", "borrowed", "inputs_stable", "acceptance"}
            and inherited["owned_roots"] == sorted(ROOTS) and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only"
            and isinstance(inherited["borrowed"], dict) and len(inherited["borrowed"]) <= MAX_FILES,
            "Original inherited namespace stability/scope differs")
    borrowed = inherited["borrowed"]
    for path, row in borrowed.items():
        absolute_name(path)
        require(path.startswith(native_run + "/strict/") and set(row) == {"source", "sha256"}
                and HASH.fullmatch(row["sha256"]), "Invalid original borrowed namespace mapping")
        logical = path[len(native_run + "/strict/"):]
        safe_name(logical)
        require(row["source"] == HOST + "/.lake/build/lib/lean/" + logical
                and not any(logical.startswith(module_path(m) + ".") for m in ROOTS),
                "Owned output leaked into borrowed namespace or wrong original source")
    input_union, outputs, passed, grouped = {}, {}, set(), {}
    gate = STATE + "/toolchains/" + abi_key(expected["identity"]) + "/bin/lean"
    real = COMPILER_PREFIX + "/bin/lean"
    fresh_driver, incremental = raw("logs/fresh-driver.log"), raw("logs/incremental.log")
    driver_text = fresh_driver.decode("utf-8")
    incremental.decode("utf-8")
    previous_finish = start
    for record in records:
        require(set(record) == {"module", "status", "exit_code", "command", "compiler_command", "compiler_sha256",
                                "source_sha256", "imports_sha256", "inputs_stable", "started_unix",
                                "elapsed_seconds", "log_sha256", "outputs_sha256"}, "Native fresh receipt schema differs")
        module = record["module"]
        stem = module_path(module)
        arguments = ["-DwarningAsError=true", "-j1", "-M7000", "-o", native_run + "/strict/" + stem + ".olean",
                     "-i", native_run + "/strict/" + stem + ".ilean", HOST + "/" + stem + ".lean"]
        require(record["status"] == "passed" and type(record["exit_code"]) is int and record["exit_code"] == 0
                and record["inputs_stable"] is True and record["compiler_sha256"] == COMPILER_HASH
                and record["source_sha256"] == root_sources[module]
                and record["command"] == [gate, *arguments] and record["compiler_command"] == [real, *arguments],
                "Original compiler command/hash/source/stability differs: " + module)
        require(("+ " + " ".join(record["command"])) in driver_text.splitlines(),
                "Actual original strict-driver invocation is missing")
        record_start = number(record["started_unix"], "native root start")
        record_elapsed = number(record["elapsed_seconds"], "native root elapsed time")
        require(start - 2 <= record_start <= finish and record_start >= previous_finish - 2
                and record_start + record_elapsed <= finish + 2, "Native root timing/order differs")
        previous_finish = record_start + record_elapsed
        log = raw("logs/" + module + ".log")
        require(sha(log) == record["log_sha256"] and HASH.fullmatch(record["log_sha256"]), "Original root log hash differs")
        require(log in fresh_driver, "Original root output is absent from the original fresh-driver stream")
        own_outputs = hash_map(record["outputs_sha256"], "fresh output hashes")
        require(set(own_outputs) == {"strict/" + stem + suffix for suffix in SUFFIXES}, "Fresh companion inventory differs")
        for relative, digest in own_outputs.items():
            name = run + "/" + relative
            require(name not in outputs and inventory.get(name) == digest and name in packet["retained"],
                    "Original fresh companion body missing/changed")
            outputs[name] = digest
        inputs = hash_map(record["imports_sha256"], "original imported inputs")
        require(inputs, "Empty original import inventory")
        module_groups, imported = {}, set()
        for path, digest in inputs.items():
            category, dependency, suffix, logical = imported_module(path, native_run, sources["packages"])
            imported.add(dependency)
            module_groups.setdefault((category, dependency), set()).add(suffix)
            if path in input_union:
                require(input_union[path] == digest, "Same original input changed between fresh roots")
            input_union[path] = digest
            if category == "project":
                require(dependency in sources["closure"], "Imported project source absent from immutable closure")
                if dependency in ROOTS:
                    require(dependency in passed and outputs.get(run + "/strict/" + logical) == digest,
                            "Owned import is not the preceding fresh owned output")
                else:
                    require(path in borrowed and borrowed[path]["sha256"] == digest,
                            "Borrowed project input lacks matching original namespace provenance")
        require(set(expected["direct_imports"][module]) | {"Init"} <= imported,
                "Original native input inventory omits a literal import or Init")
        for (category, dependency), actual in module_groups.items():
            needed = SUFFIXES - ({".ilean"} if category == "toolchain" else set())
            require(needed <= actual, "Imported module omits a required compiler companion: " + dependency)
        grouped[module] = len(inputs)
        passed.add(module)
    body_index = decode(raw("input-bodies.json"))
    require(set(body_index) == {"schema", "source_commit", "imports_sha256", "bodies"}
            and body_index["schema"] == INPUT_SCHEMA and body_index["source_commit"] == expected["reviewed_commit"]
            and body_index["imports_sha256"] == input_union, "Original preserved input-path union differs")
    bodies = body_index["bodies"]
    require(isinstance(bodies, dict) and set(bodies) == set(input_union.values()), "Original input-body digest inventory differs")
    body_members = set()
    for digest, row in bodies.items():
        require(HASH.fullmatch(digest) and set(row) == {"file", "bytes"}
                and row["file"] == "input-bodies/" + digest, "Original input-body location differs")
        size = integer(row["bytes"], "original input body bytes")
        name = run + "/" + row["file"]
        require(inventory.get(name) == digest and sizes.get(name) == size, "Original imported body bytes differ")
        body_members.add(name)
    native_members = {run + "/" + name for name in (
        "plan.json", "summary.json", "strict-results.json", "strict-inherited.json", "input-bodies.json",
        "logs/incremental.log", "logs/fresh-driver.log")}
    native_members |= {run + "/logs/" + m + ".log" for m in ROOTS} | set(outputs) | body_members
    require(native_members == {name for name in inventory if name.startswith(run + "/")},
            "Extra/missing original native run member")
    audit = verify_audit(raw("logs/" + AUDIT + ".log"), sources["audit_source"])
    return {"run_directory": run, "fresh_roots": sorted(ROOTS), "fresh_output_companions": len(outputs),
            "strict_input_stability_attested": True, "inherited_namespace_stability_attested": True,
            "unique_imported_paths": len(input_union), "original_preserved_input_bodies": len(bodies),
            "original_preserved_input_paths": len(input_union), "root_imported_path_counts": grouped,
            "input_evidence": {path: {"sha256": digest, "member": run + "/input-bodies/" + digest}
                               for path, digest in sorted(input_union.items())},
            "native_records": records, "audit": audit}

def verify_job_commands(log_bytes, expected, packet, native):
    text = log_bytes.decode("utf-8")
    commands = ["+ lake --no-ansi --wfail build " + " ".join("+" + m + ":olean" for m in sorted(ROOTS))]
    commands.extend("+ " + " ".join(r["command"]) for r in native["native_records"])
    for command in commands:
        require(any(line.endswith(command) for line in text.splitlines()), "Actual original job invocation missing: " + command)
    native_run = STATE + "/" + packet["run"]
    tail = (" " + HOST + "/tools/lean/ci.py --repo " + HOST + " --state " + STATE
            + " _strict --plan " + native_run + "/plan.json --run " + native_run + " --memory-mib 7000")
    drivers = [line.split("+ lake env ", 1)[1] for line in text.splitlines()
               if "+ lake env " in line and line.endswith(tail)]
    require(len(drivers) == 1, "Missing/ambiguous actual native fresh-driver command")
    interpreter = drivers[0][:-len(tail)]
    require(interpreter.startswith("/opt/hostedtoolcache/Python/3.12.")
            and interpreter.endswith(("/bin/python", "/bin/python3", "/bin/python3.12"))
            and " " not in interpreter, "Unexpected actual native checker interpreter")

def dag_self_test():
    import copy
    verify, schema = verify_type_dag, DAG_SCHEMA
    basic = {
        "schema": schema,
        "names": [["anonymous"], ["str", 0, "test_fixture"]],
        "levels": [["zero"]],
        "expressions": [["sort", 0], ["bvar", 0], ["bvar", 1],
                        ["forallE", 0, 1, 2, "default"], ["forallE", 1, 0, 3, "default"]],
        "root": 4,
        "universe_parameters": [],
    }
    rich = {
        "schema": schema,
        "names": [["anonymous"], ["str", 0, "u"], ["str", 0, "α"], ["str", 0, "Eq"],
                  ["str", 0, "Struct"], ["str", 0, "x"]],
        "levels": [["zero"], ["param", 1], ["succ", 0], ["max", 1, 2], ["imax", 3, 1]],
        "expressions": [
            ["const", 3, [4]], ["sort", 4], ["litNat", 7], ["litStr", "literal ... sorryAx \u0000 λ"],
            ["app", 0, 2], ["app", 4, 3], ["proj", 4, 0, 5], ["bvar", 0],
            ["lam", 5, 1, 7, "implicit"], ["app", 8, 6],
            ["letE", 5, 1, 9, 7, False], ["forallE", 2, 1, 10, "instImplicit"]],
        "root": 11,
        "universe_parameters": [1],
    }
    def encode(value):
        return json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    
    assert verify(encode(basic), [])["outer_binders"][0]["kind"] == "default"
    details = verify(encode(rich), ["u"])
    assert details["closed"] is True and details["metadata_nodes"] == 0
    assert details["expressions"] == 12 and details["universe_parameters"] == [1]
    strict = copy.deepcopy(rich)
    strict["expressions"][8][4] = "strictImplicit"
    verify(encode(strict), ["u"])
    nondep = copy.deepcopy(rich)
    nondep["expressions"][10][4:] = [3, True]
    verify(encode(nondep), ["u"])
    aliases = {
        "schema": schema,
        "names": [["anonymous"], ["str", 0, "a.b"], ["str", 0, "a"], ["str", 2, "b"],
                  ["num", 0, 1], ["str", 0, "1"]],
        "levels": [],
        "expressions": [["const", 1, []], ["const", 3, []], ["app", 0, 1],
                        ["const", 4, []], ["const", 5, []], ["app", 3, 4], ["app", 2, 5]],
        "root": 6, "universe_parameters": [],
    }
    verify(encode(aliases), [])
    chain = {"schema": schema, "names": [["anonymous"]] + [["str", i, "x"] for i in range(500)],
             "levels": [["zero"]], "expressions": [["sort", 0]], "root": 0,
             "universe_parameters": list(range(1, 501))}
    assert len(json.dumps(verify(encode(chain)))) < 10000
    
    failures = []
    def rejects(label, callback):
        try:
            callback()
        except (ValueError, KeyError, TypeError, RecursionError):
            failures.append(label)
        else:
            raise AssertionError("Malformed DAG fixture accepted: " + label)
    
    def change_and_reject(label, original, mutator, display=None):
        value = copy.deepcopy(original)
        mutator(value)
        rejects(label, lambda: verify(encode(value), display))
    
    cases = [
        ("unknown schema", basic, lambda p: p.update(schema="unknown"), []),
        ("extra top-level field", basic, lambda p: p.update(ignored=True), []),
        ("missing exact universe Names", basic, lambda p: p.pop("universe_parameters"), []),
        ("unknown Name constructor", basic, lambda p: p["names"][1].__setitem__(0, "displayName"), []),
        ("missing Name field", basic, lambda p: p["names"][1].pop(), []),
        ("Name cycle", basic, lambda p: p["names"][1].__setitem__(1, 1), []),
        ("Name Boolean reference", basic, lambda p: p["names"][1].__setitem__(1, False), []),
        ("Name nonstring component", basic, lambda p: p["names"][1].__setitem__(2, 7), []),
        ("Name negative number", aliases, lambda p: p["names"][4].__setitem__(2, -1), []),
        ("Name Boolean number", aliases, lambda p: p["names"][4].__setitem__(2, True), []),
        ("duplicate structural Name", basic, lambda p: p["names"].append(["anonymous"]), []),
        ("unreachable Name", basic, lambda p: p["names"].append(["str", 0, "unused"]), []),
        ("unbound universe", rich, lambda p: p.update(universe_parameters=[]), []),
        ("duplicate universe Name", rich, lambda p: p.update(universe_parameters=[1, 1]), ["u", "u"]),
        ("bad universe Name reference", rich, lambda p: p.update(universe_parameters=[100]), ["u"]),
        ("Level metavariable", rich, lambda p: p["levels"][1].__setitem__(0, "mvar"), ["u"]),
        ("Level cycle", rich, lambda p: p["levels"][2].__setitem__(1, 2), ["u"]),
        ("Level float reference", rich, lambda p: p["levels"][2].__setitem__(1, 0.0), ["u"]),
        ("Level missing right child", rich, lambda p: p["levels"][3].pop(), ["u"]),
        ("duplicate Level", basic, lambda p: p["levels"].append(["zero"]), []),
        ("unreachable Level", basic, lambda p: p["levels"].append(["succ", 0]), []),
        ("unknown Expr constructor", basic, lambda p: p["expressions"][0].__setitem__(0, "placeholder"), []),
        ("free variable", basic, lambda p: p["expressions"].__setitem__(1, ["fvar", 0]), []),
        ("expression metavariable", basic, lambda p: p["expressions"].__setitem__(1, ["mvar", 0]), []),
        ("metadata omission", basic, lambda p: p["expressions"].__setitem__(1, ["mdata", 0]), []),
        ("Expr forward reference", basic, lambda p: p["expressions"][3].__setitem__(3, 4), []),
        ("Expr cycle", basic, lambda p: p["expressions"][3].__setitem__(3, 3), []),
        ("bad binder annotation", basic, lambda p: p["expressions"][3].__setitem__(4, "explicit"), []),
        ("missing binder annotation", basic, lambda p: p["expressions"][3].pop(), []),
        ("Boolean bvar index", basic, lambda p: p["expressions"][1].__setitem__(1, False), []),
        ("negative bvar index", basic, lambda p: p["expressions"][1].__setitem__(1, -1), []),
        ("open binder body", basic, lambda p: p["expressions"][2].__setitem__(1, 20), []),
        ("open binder domain", basic, lambda p: p["expressions"][4].__setitem__(2, 1), []),
        ("duplicate Expr", basic, lambda p: p["expressions"].append(["bvar", 0]), []),
        ("unreachable Expr", basic, lambda p: p["expressions"].append(["litNat", 123]), []),
        ("missing expression", basic, lambda p: p["expressions"].pop(), []),
        ("wrong type root", basic, lambda p: p.update(root=0), []),
        ("Boolean type root", basic, lambda p: p.update(root=False), []),
        ("float type root", basic, lambda p: p.update(root=4.0), []),
        ("root out of bounds", basic, lambda p: p.update(root=5), []),
        ("bad constant levels field", rich, lambda p: p["expressions"][0].__setitem__(2, 4), ["u"]),
        ("bad constant level reference", rich, lambda p: p["expressions"][0].__setitem__(2, [100]), ["u"]),
        ("missing projection structure", rich, lambda p: p["expressions"][6].pop(1), ["u"]),
        ("Boolean projection index", rich, lambda p: p["expressions"][6].__setitem__(2, False), ["u"]),
        ("negative natural literal", rich, lambda p: p["expressions"][2].__setitem__(1, -1), ["u"]),
        ("nonstring string literal", rich, lambda p: p["expressions"][3].__setitem__(1, 123), ["u"]),
        ("unpaired surrogate literal", rich, lambda p: p["expressions"][3].__setitem__(1, "\ud800"), ["u"]),
        ("missing let flag", rich, lambda p: p["expressions"][10].pop(), ["u"]),
        ("numeric let flag", rich, lambda p: p["expressions"][10].__setitem__(5, 1), ["u"]),
    ]
    for args in cases:
        change_and_reject(*args)
    rejects("pretty-printer sentinel", lambda: verify("failed to pretty print expression"))
    rejects("truncated constructor JSON", lambda: verify(encode(basic)[:-1]))
    rejects("duplicate nested JSON key", lambda: verify(encode(basic).replace('"root":4', '"root":4,"root":4')))
    rejects("nonfinite JSON index", lambda: verify(encode(basic).replace('"root":4', '"root":NaN')))
    rejects("wrong universe display count", lambda: verify(encode(rich), []))
    
    return {"fixture_only": True, "positive_cases": 6, "rejections": failures}

def fixture_audit():
    """Synthetic structural records only; never compiler or acceptance evidence."""
    quote = chr(96)
    source = ("module\n" + "\n".join("public import " + o + "\nimport all " + o for o in sorted(OWNERS))
              + "\nlet owners : Array Name := #[" + ",".join(quote + o for o in sorted(OWNERS)) + "]\n"
              + "let required : Array (Name × Name × String) := #["
              + ",".join("(" + quote + n + ", " + quote + o + ', "theorem")' for n, o in HEADS.items()) + "]\n"
              + "unless owners.size == 6 && required.size == 11 do\n"
              + "\n".join(("info.type.hasMVar", "info.type.hasFVar", "info.type.hasLooseBVars",
                            "fullEnv.constants.fold", "fullEnv.getModuleIdxFor? name", "collectAxioms name",
                            "env.setExporting false", "env.setExporting true", "ExprStructMap",
                            "Expr.equal decoded expression", "decodedParameters == parameters",
                            "DiscPhysicalEquationTypeDag.checkedEncoding info.type info.levelParams",
                            '("type_roundtrip", toJson true)', DAG_SCHEMA))).encode()
    graph = {"schema": DAG_SCHEMA, "names": [["anonymous"], ["str", 0, "test_fixture"]],
             "levels": [["zero"]], "expressions": [["sort", 0], ["bvar", 0], ["bvar", 1],
             ["forallE", 0, 1, 2, "default"], ["forallE", 1, 0, 3, "default"]],
             "root": 4, "universe_parameters": []}
    rows, totals = [], Counter()
    for name, owner in HEADS.items():
        rows.append(("PUBLIC", {"name": name, "module": owner, "kind": "theorem", "level_parameters": [],
                                 "type_fingerprint": 17, "type_encoding": DAG_SCHEMA, "type_roundtrip": True,
                                 "type": json.dumps(graph, separators=(",", ":"))}))
    for i, owner in enumerate(sorted(OWNERS)):
        names = [name for name, module in HEADS.items() if module == owner]
        names += ["_private." + owner + ".0.fixture" + str(k) for k in range(10 + (1 if i < 4 else 0))]
        for name in names:
            private = name.startswith("_private.")
            rows.append(("AXIOMS", {"name": name, "module": owner, "kind": "theorem", "private": private,
                                    "exported": not private, "required_public": name in HEADS,
                                    "type_fingerprint": 17, "axioms": sorted(STD3)}))
        count = sum(module == owner for module in HEADS.values())
        counts = {"declarations": len(names), "private": len(names) - count, "exported": count,
                  "required_public": count, "required_theorems": count, "required_definitions": 0, "required_inductives": 0}
        totals.update(counts)
        rows.append(("ORIGIN", {"module": owner, **counts, "distinct_axioms": sorted(STD3)}))
    rows.append(("TOTAL", {"modules": 6, **totals, "allowed_axioms": sorted(STD3), "distinct_axioms": sorted(STD3)}))
    return source, rows

def fixture_audit_bytes(rows):
    return ("\n".join("DISC_PHYSICAL_EQUATION_" + kind + " " + json.dumps(row) for kind, row in rows) + "\n").encode()

def fixture_native(directory):
    source, rows = fixture_audit()
    run = "runs/1234567890123456789"
    native = STATE + "/" + run
    packet = {"run": run, "inventory": {}, "sizes": {}, "retained": {}, "metadata": {"created_unix": 40}}
    expected = {"identity": {"fixture_only": True}, "reviewed_commit": "f" * 40,
                "files": {module_path(m) + ".lean": {"sha256": "1" * 64} for m in ROOTS},
                "direct_imports": {}}
    dependency = "JainFirst.TestFixtureDependency"
    sources = {"closure": {m: {} for m in ROOTS | {dependency}}, "packages": {}, "audit_source": source}
    order = [CREDITED, PREFIX + "OrdinaryGeometry", PREFIX + "OrdinaryNative", PREFIX + "Ordinary",
             PREFIX + "Trine", PREFIX + "Consumer", AUDIT]
    def put(relative, body, retain=True):
        name = run + "/" + relative
        packet["inventory"][name], packet["sizes"][name] = sha(body), len(body)
        if retain:
            path = Path(directory) / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(body)
            packet["retained"][name] = str(path)
        return sha(body)
    def putjson(relative, value):
        put(relative, json.dumps(value, sort_keys=True).encode())
    imports, bodies, borrowed = {}, {}, {}
    for suffix in SUFFIXES - {".ilean"}:
        path = COMPILER_PREFIX + "/lib/lean/Init" + suffix
        body = ("TEST FIXTURE, NO COMPILER: " + path).encode()
        digest = sha(body)
        imports[path] = digest
        bodies[digest] = body
    for suffix in SUFFIXES:
        logical = module_path(dependency) + suffix
        path = native + "/strict/" + logical
        body = ("TEST FIXTURE, NO COMPILER: " + path).encode()
        digest = sha(body)
        imports[path], bodies[digest] = digest, body
        borrowed[path] = {"source": HOST + "/.lake/build/lib/lean/" + logical, "sha256": digest}
    records, input_union, driver = [], {}, bytearray()
    last_outputs, previous = {}, None
    gate = STATE + "/toolchains/" + abi_key(expected["identity"]) + "/bin/lean"
    for i, module in enumerate(order):
        stem = module_path(module)
        actual_inputs = {**imports, **last_outputs}
        expected["direct_imports"][module] = ["Init", dependency] + ([previous] if previous else [])
        output_hashes, new_outputs = {}, {}
        for suffix in SUFFIXES:
            relative = "strict/" + stem + suffix
            body = ("TEST FIXTURE, NO COMPILER: " + relative).encode()
            digest = put(relative, body)
            output_hashes[relative] = digest
            new_outputs[native + "/" + relative] = digest
            bodies[digest] = body
        arguments = ["-DwarningAsError=true", "-j1", "-M7000", "-o", native + "/strict/" + stem + ".olean",
                     "-i", native + "/strict/" + stem + ".ilean", HOST + "/" + stem + ".lean"]
        command = [gate, *arguments]
        log = fixture_audit_bytes(rows) if module == AUDIT else ("TEST FIXTURE LOG: " + module + "\n").encode()
        driver.extend(("+ " + " ".join(command) + "\n").encode() + log)
        record = {"module": module, "status": "passed", "exit_code": 0, "command": command,
                  "compiler_command": [COMPILER_PREFIX + "/bin/lean", *arguments],
                  "compiler_sha256": COMPILER_HASH, "source_sha256": "1" * 64,
                  "imports_sha256": actual_inputs, "inputs_stable": True,
                  "started_unix": 11 + i * 2, "elapsed_seconds": 1,
                  "log_sha256": put("logs/" + module + ".log", log), "outputs_sha256": output_hashes}
        records.append(record)
        input_union.update(actual_inputs)
        last_outputs, previous = new_outputs, module
    plan = {"schema": SCHEMA, "action": ACTION, "base": None, "comparison_base": None,
            "source_commit": expected["reviewed_commit"], "roots": sorted(ROOTS), "audits": [AUDIT],
            "whole_project": False, "source_sha256": {m: "1" * 64 for m in ROOTS}, "changed_paths": []}
    summary = {"schema": SCHEMA, "identity": expected["identity"], "plan": plan, "started_unix": 10,
               "status": "strict-roots-passed-review-required", "acceptance": "none",
               "finished_unix": 30, "elapsed_seconds": 20, "exit_code": 0}
    putjson("plan.json", plan)
    putjson("summary.json", summary)
    putjson("strict-results.json", {"records": records, "audits": [AUDIT],
                                   "acceptance": "compiler-results-only-independent-audit-review-required"})
    putjson("strict-inherited.json", {"owned_roots": sorted(ROOTS), "borrowed": borrowed, "inputs_stable": True,
                                     "acceptance": "dependency-progress-only"})
    body_index = {"schema": INPUT_SCHEMA, "source_commit": expected["reviewed_commit"],
                  "imports_sha256": input_union, "bodies": {}}
    for digest in set(input_union.values()):
        body = bodies[digest]
        put("input-bodies/" + digest, body, False)
        body_index["bodies"][digest] = {"file": "input-bodies/" + digest, "bytes": len(body)}
    putjson("input-bodies.json", body_index)
    put("logs/fresh-driver.log", bytes(driver))
    put("logs/incremental.log", b"TEST FIXTURE ONLY\n")
    return packet, expected, sources, putjson

def retained_inventory(directory, required_sha256):
    """Rebind retained originals and immutable source copies after all validation."""
    directory = Path(directory)
    retained = {}
    for path in sorted(directory.rglob("*")):
        require(not path.is_symlink(), "Unexpected link in retained evidence")
        if path.is_file():
            relative = path.relative_to(directory).as_posix()
            digest = file_hash(path)
            if relative in required_sha256:
                require(digest == required_sha256[relative],
                        "Retained original or immutable source changed: " + relative)
            retained[relative] = digest
    require(set(required_sha256) <= set(retained), "Required retained original/source evidence disappeared")
    return retained

def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    commands.add_parser("self-test", help="Run bounded rejection fixtures; creates no acceptance evidence")
    verify = commands.add_parser("verify")
    for option in ("repo", "expected", "expected-sha256", "zip", "artifact-json", "run-json", "jobs-json", "job-log", "out"):
        verify.add_argument("--" + option, required=True)
    args = parser.parse_args(argv)
    if args.mode == "self-test":
        print(json.dumps(self_test(), indent=2, sort_keys=True))
        return 0
    expected, expected_raw = load_expectations(args.expected, args.expected_sha256)
    raw_provider = {name: read_small(path, MAX_LOG if name == "job.log" else MAX_JSON) for name, path in {
        "artifact.json": args.artifact_json, "run.json": args.run_json,
        "jobs.json": args.jobs_json, "job.log": args.job_log}.items()}
    provider = verify_provider(*(decode(raw_provider[name]) for name in ("artifact.json", "run.json", "jobs.json")),
                               raw_provider["job.log"], expected)
    directory = Path(args.out).absolute()
    if directory.exists():
        require(directory.is_dir() and not directory.is_symlink() and not any(directory.iterdir()),
                "Receiver output directory must be new or empty")
    else:
        directory.mkdir(parents=True)
    receiver_raw = read_small(__file__)
    tests = self_test()
    sources = verify_sources(args.repo, expected, directory)
    packet = receive_archive(args.zip, directory, expected, provider)
    verify_pack_binding(packet, provider, expected, raw_provider["job.log"])
    native = verify_native(packet, expected, sources)
    verify_job_commands(raw_provider["job.log"], expected, packet, native)
    provenance = directory / "independent-provenance"
    provenance.mkdir(exist_ok=True)
    (provenance / "expected.json").write_bytes(expected_raw)
    (provenance / "receiver.py").write_bytes(receiver_raw)
    for name, data in raw_provider.items():
        (provenance / name).write_bytes(data)
    write_json(directory / "receiver-self-test.json", tests)
    write_json(directory / "project-source-closure.json", sources["closure"])
    write_json(directory / "source-identity.json", {"commits": sources["commits"], "locked_packages": sources["packages"]})
    write_json(directory / "complete-public-types.json", native["audit"]["public"])
    write_json(directory / "public-type-structures.json", native["audit"]["structures"])
    write_json(directory / "actual-origin-declarations.json", native["audit"]["declarations"])
    write_json(directory / "actual-origin-summaries.json", native["audit"]["origins"])
    write_json(directory / "native-input-evidence.json", native["input_evidence"])
    write_json(directory / "original-checkpoint-inventory.json",
               {name: {"sha256": digest, "bytes": packet["sizes"][name]} for name, digest in packet["inventory"].items()})
    require(read_small(__file__) == receiver_raw, "Receiver implementation changed during reception")
    required_retained = {name: packet["inventory"][name] for name in packet["retained"]}
    required_retained.update({"source/" + entry["path"]: entry["sha256"] for entry in sources["closure"].values()})
    required_retained.update({"source/" + path: entry["sha256"] for path, entry in expected["files"].items()})
    required_retained.update({"independent-provenance/" + name: sha(data) for name, data in raw_provider.items()})
    required_retained.update({
        "independent-provenance/expected.json": sha(expected_raw),
        "independent-provenance/receiver.py": sha(receiver_raw),
        "independent-provenance/executed-workflow.yml": expected["producer"]["workflow_file"]["sha256"],
    })
    retained = retained_inventory(directory, required_retained)
    result = {
        "schema": RESULT_SCHEMA, "result": "original-bytes-and-reviewed-audit-consistent",
        "acceptance": "no-mathematical-status-change; independent-original-contract-review-required",
        "implementation_history": "new v2 implementation after executor loss; no byte continuity with unaccepted08b90",
        "repository": REPOSITORY, "action": ACTION, "reviewed_commit": expected["reviewed_commit"],
        "source_commit": expected["reviewed_commit"],
        "source_sha256": {module_path(m) + ".lean": expected["files"][module_path(m) + ".lean"]["sha256"] for m in sorted(ROOTS)},
        "type_encoding": DAG_SCHEMA, "public_type_sha256": native["audit"]["public_type_sha256"],
        "receiver_sha256": sha(receiver_raw), "expected_sha256": sha(expected_raw),
        "compiler_config_identity": expected["identity"], "provider": provider,
        "original_checkpoint": {key: packet[key] for key in (
            "zip_sha256", "zip_bytes", "gzip_sha256", "gzip_bytes", "tar_sha256", "tar_bytes", "metadata_sha256")},
        "original_checkpoint_inventory_sha256": retained["original-checkpoint-inventory.json"],
        "project_source_closure_modules": len(sources["closure"]),
        "project_source_closure_sha256": retained["project-source-closure.json"],
        "complete_public_types_sha256": retained["complete-public-types.json"],
        "public_type_structures_sha256": retained["public-type-structures.json"],
        "native_input_evidence_sha256": retained["native-input-evidence.json"],
        "actual_origin_declarations_sha256": retained["actual-origin-declarations.json"],
        "audit_summary": native["audit"]["summary"],
        **{key: value for key, value in native.items() if key not in {"audit", "input_evidence", "native_records"}},
        "retained_files_sha256": retained,
        "limitations": [
            "The reviewed native checker attests before/after source and imported-input stability; no compiler replay is claimed.",
            "Every original recorded input body is independently hashed from the original provider artifact; no missing body is reconstructed. The bulk cache and input bodies are not copied into this small retained packet and remain subject to provider retention.",
            "The small packet retains all 42 fresh outputs, original logs and receipts, complete original inventory and provider identity, exact complete types and source closure; it cannot replay every imported binary after original-artifact expiry.",
            "Cache/source correspondence and package provenance remain the reviewed native Lake workflow and separately qualified cache provenance.",
            "A separate independent original-contract review is still required before any mathematical status change."
        ],
    }
    write_json(directory / "verification.json", result)
    print(json.dumps({"result": result["result"], "verification": str(directory / "verification.json"),
                      "verification_sha256": file_hash(directory / "verification.json"),
                      "fresh_roots": len(native["fresh_roots"]), "fresh_outputs": native["fresh_output_companions"],
                      "actual_origin_declarations": native["audit"]["summary"]["declarations"],
                      "complete_public_types": len(native["audit"]["public"])}, sort_keys=True))
    return 0

def self_test():
    """Bounded synthetic tests only. Never creates verification.json or contract acceptance."""
    import copy
    import tarfile
    dag = dag_self_test()
    failures = list(dag["rejections"])
    def rejects(label, callback):
        try:
            callback()
        except (ValueError, KeyError, TypeError, RecursionError, EOFError, OSError, zipfile.BadZipFile):
            failures.append(label)
        else:
            raise AssertionError("Malformed verification fixture accepted: " + label)
    rejects("duplicate JSON object key", lambda: decode(b'{"a":1,"a":2}'))
    rejects("nonfinite JSON value", lambda: decode(b'{"a":NaN}'))
    rejects("relative path traversal", lambda: safe_name("runs/x/../foreign"))
    rejects("noncanonical relative path", lambda: safe_name("./checkpoint.json"))
    require(lean_imports(b"module\n/- outer /- nested -/ -/\npublic import all Foo.Bar\nimport/-gap-/ Baz\n") == ["Baz", "Foo.Bar"],
            "Literal source import parser fixture failed")
    rejects("unsupported import syntax", lambda: lean_imports("module\nimport «Unknown»\n".encode()))
    source, rows = fixture_audit()
    require(verify_audit(fixture_audit_bytes(rows), source)["summary"]["declarations"] == 75,
            "Valid synthetic exhaustive audit fixture failed")
    audit_changes = [
        ("raw pretty-printer placeholder", lambda r: r[0][1].update(type="failed to pretty print expression")),
        ("legacy PUBLIC schema", lambda r: r[0][1].pop("type_encoding")),
        ("roundtrip false", lambda r: r[0][1].update(type_roundtrip=False)),
        ("roundtrip numeric flag", lambda r: r[0][1].update(type_roundtrip=1)),
        ("wrong PUBLIC encoding", lambda r: r[0][1].update(type_encoding="unreviewed")),
        ("public fingerprint mismatch", lambda r: r[0][1].update(type_fingerprint=99)),
        ("public universe inventory drift", lambda r: r[0][1].update(level_parameters=["u"])),
        ("missing public type", lambda r: r.pop(0)),
        ("duplicate public type", lambda r: r.append(copy.deepcopy(r[0]))),
        ("foreign recursive axiom", lambda r: next(x for k, x in r if k == "AXIOMS")["axioms"].append("sorryAx")),
        ("missing private actual-origin declaration", lambda r: r.pop(next(i for i, (k, x) in enumerate(r) if k == "AXIOMS" and x["private"]))),
        ("wrong actual origin", lambda r: next(x for k, x in r if k == "AXIOMS").update(module="Foreign")),
    ]
    for label, change in audit_changes:
        altered = copy.deepcopy(rows)
        change(altered)
        rejects(label, lambda altered=altered: verify_audit(fixture_audit_bytes(altered), source))
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        expected = {"identity": {"fixture_only": True}, "reviewed_commit": "f" * 40}
        cache = "cache/" + abi_key(expected["identity"]) + "/artifacts/" + "f" * 180 + ".olean"
        bodies = {cache: b"TEST FIXTURE, NOT A LEAN ARTIFACT", "runs/1234567890/plan.json": b'{"fixture_only":true}'}
        metadata = {"schema": SCHEMA, "identity": expected["identity"],
                    "files_sha256": {p: sha(b) for p, b in bodies.items()}, "created_unix": 1,
                    "acceptance": "cache-and-progress-only", "source_commit": expected["reviewed_commit"], "producer": {}}
        def tar_bytes(extra=(), tamper=False, sparse=False):
            output = io.BytesIO()
            with tarfile.open(fileobj=output, mode="w", format=tarfile.PAX_FORMAT) as tar:
                all_files = [("checkpoint.json", json.dumps(metadata).encode()), *bodies.items(), *extra]
                for name, body in all_files:
                    info = tarfile.TarInfo(name)
                    info.mtime = 123.25
                    if sparse:
                        info.pax_headers = {"GNU.sparse.name": name}
                    if tamper and name == cache:
                        body += b"bad"
                    info.size = len(body)
                    tar.addfile(info, io.BytesIO(body))
            return output.getvalue()
        original = tar_bytes()
        archive, serial = root / "fixture.zip", [0]
        def zip_bytes(tar_data=original, extra=False, wrong_checksum=False):
            compressed = gzip.compress(tar_data)
            with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_STORED) as zipped:
                zipped.writestr("checkpoint.tar.gz", compressed)
                zipped.writestr("checkpoint.sha256", (("0" * 64 if wrong_checksum else sha(compressed))
                                                      + "  checkpoint.tar.gz\n").encode())
                if extra:
                    zipped.writestr("foreign", b"unexpected")
        def receive():
            serial[0] += 1
            return receive_archive(archive, root / ("received-" + str(serial[0])), expected)
        zip_bytes()
        checked = receive()
        require(checked["inventory"][cache] == sha(bodies[cache]) and cache not in checked["retained"],
                "Original cache was not verified without extraction")
        ordinary = archive.read_bytes()
        end = struct.unpack("<4s4H2LH", ordinary[-22:])
        position = len(ordinary) - 22
        zip64 = struct.pack("<4sQ2H2L4Q", b"PK\x06\x06", 44, 45, 45, 0, 0, 2, 2, end[5], end[6])
        locator = struct.pack("<4sLQL", b"PK\x06\x07", 0, position, 1)
        archive.write_bytes(ordinary[:-22] + zip64 + locator + ordinary[-22:])
        require(receive()["gzip_sha256"] == checked["gzip_sha256"], "Valid ZIP64 fixture failed")
        for label, data in [
            ("tampered original member", tar_bytes(tamper=True)),
            ("duplicate original tar member", tar_bytes(extra=[(cache, bodies[cache])])),
            ("uninventoried original member", tar_bytes(extra=[("runs/1234567890/foreign", b"x")])),
            ("sparse PAX extension", tar_bytes(sparse=True)),
            ("nonzero data after tar end", original + b"x" * 512),
            ("nonaligned zero tar tail", original + b"\0")]:
            zip_bytes(data)
            rejects(label, receive)
        zip_bytes(extra=True)
        rejects("foreign ZIP member", receive)
        zip_bytes(wrong_checksum=True)
        rejects("wrong original gzip checksum", receive)
        zip_bytes()
        invalid = bytearray(archive.read_bytes())
        struct.pack_into("<L", invalid, len(invalid) - 22 + 12, 1024**3)
        archive.write_bytes(invalid)
        rejects("unbounded ZIP central directory", receive)
        zip_bytes()
        old_limit, old_hash = globals()["MAX_ZIP"], globals()["file_hash"]
        def must_not_hash(_):
            raise AssertionError("Oversize ZIP was hashed before its byte bound")
        try:
            globals()["MAX_ZIP"], globals()["file_hash"] = 100, must_not_hash
            rejects("oversize ZIP rejected before hashing", receive)
        finally:
            globals()["MAX_ZIP"], globals()["file_hash"] = old_limit, old_hash

        packet, exp, sources, putjson = fixture_native(root / "native-positive")
        successful = verify_native(packet, exp, sources)
        require(len(successful["fresh_roots"]) == 7 and successful["fresh_output_companions"] == 42,
                "Valid seven-root native structural fixture failed")
        def native_alter(label, target, change):
            packet, exp, sources, putjson = fixture_native(root / ("native-" + str(len(failures))))
            filename = packet["retained"][packet["run"] + "/" + target]
            data = decode(Path(filename).read_bytes())
            change(data)
            putjson(target, data)
            rejects(label, lambda: verify_native(packet, exp, sources))
        changes = [
            ("wrong compiler command", lambda d: d["records"][0]["command"].__setitem__(1, "-DwarningAsError=false")),
            ("wrong real compiler", lambda d: d["records"][0]["compiler_command"].__setitem__(0, "/foreign/lean")),
            ("wrong compiler hash", lambda d: d["records"][0].update(compiler_sha256="0" * 64)),
            ("changed owned source", lambda d: d["records"][0].update(source_sha256="0" * 64)),
            ("failed native root", lambda d: d["records"][0].update(status="failed")),
            ("unstable original inputs", lambda d: d["records"][0].update(inputs_stable=False)),
            ("missing fresh output", lambda d: d["records"][0]["outputs_sha256"].pop(next(iter(d["records"][0]["outputs_sha256"])))),
            ("duplicate fresh root", lambda d: d["records"].__setitem__(1, copy.deepcopy(d["records"][0]))),
            ("unrecorded compiler flag", lambda d: d["records"][0]["command"].append("--trust=1")),
            ("foreign import namespace", lambda d: d["records"][0]["imports_sha256"].update({"/foreign/Init.olean": "0" * 64})),
            ("missing imported companion", lambda d: d["records"][0]["imports_sha256"].pop(COMPILER_PREFIX + "/lib/lean/Init.ir")),
        ]
        for label, change in changes:
            native_alter(label, "strict-results.json", change)
        native_alter("inherited namespace unstable", "strict-inherited.json", lambda d: d.update(inputs_stable=False))
        native_alter("original plan source changed", "plan.json", lambda d: d.update(source_commit="0" * 40))
        native_alter("missing original input path", "input-bodies.json", lambda d: d["imports_sha256"].pop(next(iter(d["imports_sha256"]))))
        native_alter("missing original input body", "input-bodies.json", lambda d: d["bodies"].pop(next(iter(d["bodies"]))))
        native_alter("wrong original body byte count", "input-bodies.json", lambda d: next(iter(d["bodies"].values())).update(bytes=0))
        native_alter("invalid native summary status", "summary.json", lambda d: d.update(status="incremental-build-passed"))
        retained_root = root / "retained-final-rebind"
        retained_root.mkdir()
        original_log = retained_root / "original.log"
        copied_source = retained_root / "source.lean"
        original_log.write_bytes(b"original native output")
        copied_source.write_bytes(b"immutable reviewed source")
        binding = {"original.log": file_hash(original_log), "source.lean": file_hash(copied_source)}
        require(retained_inventory(retained_root, binding) == binding, "Final retained-evidence rebinding failed")
        original_log.write_bytes(b"altered original native output")
        rejects("retained original output drift", lambda: retained_inventory(retained_root, binding))
        original_log.write_bytes(b"original native output")
        copied_source.write_bytes(b"altered immutable source")
        rejects("retained immutable source drift", lambda: retained_inventory(retained_root, binding))
        copied_source.unlink()
        rejects("retained source disappeared", lambda: retained_inventory(retained_root, binding))
    return {"schema": "disc-physical-equation-receiver-tests-1da18/v2", "fixture_only": True,
            "mathematical_acceptance": False, "positive_cases": 12,
            "rejected_cases": len(failures), "rejections": failures}

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, KeyError, TypeError, OSError, EOFError, UnicodeError,
            zipfile.BadZipFile, subprocess.SubprocessError) as error:
        print(json.dumps({"result": "rejected", "reason": str(error)}), file=sys.stderr)
        raise SystemExit(1)
