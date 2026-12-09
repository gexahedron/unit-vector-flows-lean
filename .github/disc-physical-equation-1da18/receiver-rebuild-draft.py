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
                name.startswith(run + "/") and name.endswith(".json") and "/input-bodies/" not in name)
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
        else:
            require(digest == planned[name], "Original member hash differs: " + name)
    require(ended and metadata is not None and set(inventory) == set(planned) | {"checkpoint.json"},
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

def receive_archive(path, directory, expected):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "Original ZIP is absent or linked")
    size, zip_hash = path.stat().st_size, file_hash(path)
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
