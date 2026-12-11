#!/usr/bin/env python3
"""Read-only, disabled-by-default exact Fredholm evidence receiver.

No Lean execution, subprocesses, cache restore, or repository mutation.
A complete verified receipt is evidence consistency, not mathematical acceptance.
"""
from __future__ import annotations

import argparse
import base64
import collections
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
REPO_ID = 1477884363
ACTION = "continuation-analysis--parameter-fredholm"
SCHEMA = "jain-lean-checkpoint-v1"
STD3 = {"propext", "Classical.choice", "Quot.sound"}
INVENTORY_SHA = "fa21ee87dcb074f96f13ad34a280f993e6df896c269c6d051d115535aacdca09"
CONTROLLERS = {
    "tools/lean/ci.py": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
    "tools/lean/lean_gate.py": "6ca3bf0ddf9629f721a4c1c494534d33da641d4b",
}
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
MANIFEST = "ci/lean/contributions/relative-parameter-fredholm-23c584.json"
PREFIX = "JainFirst.Unconditional.RelativeContinuationFredholm."
AUDIT_COUNTS = {
    PREFIX + "RawSectionAudit": (1, 12),
    PREFIX + "CompactAudit": (16, 1),
    PREFIX + "MovingAudit": (15, 30),
    PREFIX + "CompactSelectedAudit": (1, 5),
    PREFIX + "CompactCylindricalAudit": (1, 3),
    PREFIX + "MovingRegularAttachmentAudit": (4, 19),
}
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
ANSI = re.compile(r"\x1b(?:\[[0-?]*[ -/]*[@-~]|\][^\x07\x1b]*(?:\x07|\x1b\\))")
INFO_PREFIX = re.compile(r"^(?:(?:[^\r\n]*:\d+:\d+:\s*)?info:\s*)?")
DIAGNOSTIC = re.compile(r"^(?:(?:[^\r\n]*:\d+:\d+:\s*)?)(error|warning)(?:\[[^\]\r\n]+\])?:")
MAX_CONTROL = 2 * 1024**2
CHUNK = 1024**2


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob_sha(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def no_duplicates(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON object key: " + key)
        value[key] = item
    return value


def decode_json(raw):
    try:
        return json.loads(raw, object_pairs_hook=no_duplicates)
    except (ValueError, UnicodeError) as error:
        raise VerificationError("Invalid complete JSON: " + str(error)) from error


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


EXPR_DAG_SCHEMA = "lean-expr-dag-v1"
EXPR_DAG_MAX_WORK = 1000000
DAG_REQUIRED_TYPE = "required_type: complete canonical lean-expr-dag-v1 JSON string for each required head; null otherwise"
DAG_ORIGIN_TYPE = "type: complete canonical lean-expr-dag-v1 JSON string for every originating declaration"
DAG_COMPACT_TYPE = "complete canonical lean-expr-dag-v1 JSON text after the TYPE tag"
DAG_DEFINITION_BODY = "definition_body: complete canonical lean-expr-dag-v1 JSON string for each required definition"
NAT_DECIMAL = re.compile(r"(?:0|[1-9][0-9]*)\Z")
INT_DECIMAL = re.compile(r"(?:0|-?[1-9][0-9]*)\Z")
DAG_ROW_SHAPES = {
    "string": ("string",),
    "name.anonymous": (),
    "name.str": ("name-ref", "string-ref"),
    "name.num": ("name-ref", "nat-decimal"),
    "level.zero": (),
    "level.succ": ("level-ref",),
    "level.max": ("level-ref", "level-ref"),
    "level.imax": ("level-ref", "level-ref"),
    "level.param": ("name-ref",),
    "level.mvar": ("name-ref",),
    "substring.raw": ("string-ref", "nat-decimal", "nat-decimal"),
    "source.none": (),
    "source.original": ("substring-ref", "nat-decimal", "substring-ref", "nat-decimal"),
    "source.synthetic": ("nat-decimal", "nat-decimal", "bool"),
    "syntax.missing": (),
    "syntax.node": ("source-ref", "name-ref", ("syntax-ref",)),
    "syntax.atom": ("source-ref", "string-ref"),
    "syntax.ident": ("source-ref", "substring-ref", "name-ref", ("preresolved-ref",)),
    "preresolved.namespace": ("name-ref",),
    "preresolved.decl": ("name-ref", ("string-ref",)),
    "data.string": ("string-ref",),
    "data.bool": ("bool",),
    "data.name": ("name-ref",),
    "data.nat": ("nat-decimal",),
    "data.int": ("int-decimal",),
    "data.syntax": ("syntax-ref",),
    "metadata": ((("name-ref", "data-ref"),),),
    "expr.bvar": ("nat-decimal",),
    "expr.fvar": ("name-ref",),
    "expr.mvar": ("name-ref",),
    "expr.sort": ("level-ref",),
    "expr.const": ("name-ref", ("level-ref",)),
    "expr.app": ("expr-ref", "expr-ref"),
    "expr.lam": ("name-ref", "expr-ref", "expr-ref", "binder-info"),
    "expr.forallE": ("name-ref", "expr-ref", "expr-ref", "binder-info"),
    "expr.letE": ("name-ref", "expr-ref", "expr-ref", "expr-ref", "bool"),
    "expr.litNat": ("nat-decimal",),
    "expr.litStr": ("string-ref",),
    "expr.mdata": ("metadata-ref", "expr-ref"),
    "expr.proj": ("name-ref", "nat-decimal", "expr-ref"),
}


def expr_dag_format(fmt):
    """Bind the explicit new representation, without changing any outer audit tag."""
    short = fmt["module"].rsplit(".", 1)[1]
    expected = DAG_REQUIRED_TYPE if short in ("RawSectionAudit", "MovingAudit") \
        else DAG_COMPACT_TYPE if short == "CompactAudit" else DAG_ORIGIN_TYPE
    require(fmt.get("type_encoding") == expected, "Unreviewed expression DAG type encoding")
    if short == "MovingRegularAttachmentAudit":
        require(fmt.get("definition_body_encoding") == DAG_DEFINITION_BODY,
                "Unreviewed expression DAG definition-body encoding")


def decode_expr_dag(value, maximum):
    """Reconstruct the full tagged DAG in linear space; never expand shared Expr trees.

    Node references remain exact constructor links. Row interning, typed references,
    reachability and DFS postorder make the entire parsed graph canonical. Full
    graph equality is authoritative; the structural digest is an auxiliary index.
    JSON key order and Unicode escape spelling are not Lean semantic fields.
    """
    require(isinstance(value, str) and value.strip(), "Missing complete expression DAG")
    try:
        raw = value.encode("utf-8")
    except UnicodeError as error:
        raise VerificationError("Invalid Unicode in complete expression DAG") from error
    require(len(raw) <= maximum, "Oversized complete expression DAG")
    def node_index(token):
        limit = str(EXPR_DAG_MAX_WORK)
        require(NAT_DECIMAL.fullmatch(token) is not None
                and (len(token), token) <= (len(limit), limit),
                "Noncanonical or oversized expression DAG numeric index")
        return int(token)

    def noninteger(token):
        raise VerificationError("Noninteger expression DAG numeric token: " + token[:40])

    try:
        graph = json.loads(raw, object_pairs_hook=no_duplicates, parse_int=node_index,
                           parse_float=noninteger, parse_constant=noninteger)
    except (ValueError, UnicodeError, RecursionError) as error:
        raise VerificationError("Invalid complete expression DAG JSON: " + str(error)) from error
    require(isinstance(graph, dict)
            and set(graph) == {"schema", "root", "nodes", "roundtrip"}
            and graph["schema"] == EXPR_DAG_SCHEMA and graph["roundtrip"] is True,
            "Wrong or incomplete expression DAG envelope")
    nodes, root = graph["nodes"], graph["root"]
    require(isinstance(nodes, list) and 0 < len(nodes) <= EXPR_DAG_MAX_WORK,
            "Invalid expression DAG node inventory")
    require(type(root) is int and 0 <= root < len(nodes), "Invalid expression DAG root")
    categories, children, loose = [], [], []
    interned = set()
    edge_count = 0

    def field_key(field, shape, row_index, refs):
        nonlocal edge_count
        if isinstance(shape, tuple):
            require(isinstance(field, list), "Wrong expression DAG ordered-array field")
            if len(shape) == 1:
                return tuple(field_key(item, shape[0], row_index, refs) for item in field)
            require(len(field) == len(shape), "Wrong expression DAG ordered-pair arity")
            return tuple(field_key(item, item_shape, row_index, refs)
                         for item, item_shape in zip(field, shape))
        if shape.endswith("-ref"):
            require(type(field) is int and 0 <= field < row_index,
                    "Expression DAG has a forward, cyclic, or invalid reference")
            require(categories[field] == shape[:-4], "Wrong expression DAG reference category")
            edge_count += 1
            require(len(nodes) + edge_count <= EXPR_DAG_MAX_WORK,
                    "Expression DAG exceeds the shared work bound")
            refs.append(field)
        elif shape == "bool":
            require(type(field) is bool, "Wrong expression DAG Boolean field")
        elif shape == "nat-decimal":
            require(isinstance(field, str) and NAT_DECIMAL.fullmatch(field),
                    "Noncanonical expression DAG Nat decimal")
        elif shape == "int-decimal":
            require(isinstance(field, str) and INT_DECIMAL.fullmatch(field),
                    "Noncanonical expression DAG Int decimal")
        elif shape == "binder-info":
            require(field in ("default", "implicit", "strictImplicit", "instImplicit"),
                    "Unknown expression DAG binder information")
        else:
            require(shape == "string" and isinstance(field, str),
                    "Wrong expression DAG literal string")
            try:
                field.encode("utf-8")
            except UnicodeError as error:
                raise VerificationError("Invalid Unicode scalar in expression DAG string") from error
        return field

    for index, row in enumerate(nodes):
        require(isinstance(row, list) and row and isinstance(row[0], str)
                and row[0] in DAG_ROW_SHAPES, "Unknown expression DAG constructor")
        tag, shape = row[0], DAG_ROW_SHAPES[row[0]]
        require(len(row) == len(shape) + 1, "Wrong expression DAG constructor arity")
        refs = []
        key = (tag,) + tuple(field_key(field, spec, index, refs)
                             for field, spec in zip(row[1:], shape))
        require(key not in interned, "Duplicate structurally identical expression DAG row")
        interned.add(key)
        categories.append(tag.split(".", 1)[0])
        children.append(refs)
        require(tag not in ("expr.fvar", "expr.mvar", "level.mvar"),
                "Free or metavariable in closed expression DAG")
        needed = 0
        if tag == "expr.bvar":
            # A closed finite DAG cannot bind an index at least its node count.
            # Compare decimal strings before converting this bounded index.
            limit = str(len(nodes))
            require((len(row[1]), row[1]) < (len(limit), limit),
                    "Loose bound variable in closed expression DAG")
            needed = int(row[1]) + 1
        elif tag in ("expr.lam", "expr.forallE"):
            needed = max(loose[row[2]], max(0, loose[row[3]] - 1))
        elif tag == "expr.letE":
            needed = max(loose[row[2]], loose[row[3]], max(0, loose[row[4]] - 1))
        elif tag.startswith("expr."):
            needed = max((loose[ref] for ref in refs if categories[ref] == "expr"), default=0)
        loose.append(needed)
        if tag == "expr.const":
            name = nodes[row[1]]
            is_sorry = name[0] == "name.str" and nodes[name[1]][0] == "name.anonymous" \
                and nodes[name[2]] == ["string", "sorryAx"]
            require(not is_sorry, "sorryAx in closed expression DAG")

    require(categories[root] == "expr", "Expression DAG root has the wrong category")
    require(loose[root] == 0, "Loose bound variable in closed expression DAG")
    seen, order, stack = set(), [], [(root, False)]
    while stack:
        index, leaving = stack.pop()
        if leaving:
            order.append(index)
        elif index not in seen:
            seen.add(index)
            stack.append((index, True))
            stack.extend((child, False) for child in reversed(children[index]))
    require(len(seen) == len(nodes), "Unreachable or hidden expression DAG node")
    require(order == list(range(len(nodes))), "Noncanonical expression DAG DFS postorder")
    canonical = json.dumps(graph, ensure_ascii=False, sort_keys=True,
                           separators=(",", ":"), allow_nan=False).encode("utf-8")
    summary = {"schema": EXPR_DAG_SCHEMA, "nodes": len(nodes), "reference_edges": edge_count,
               "closed": True, "roundtrip": True, "structural_sha256": sha(canonical)}
    return graph, summary


def equal_expr_dags(left, right, maximum):
    """Compare every canonical constructor/payload, not a hash, fingerprint or repr."""
    left_graph, _ = decode_expr_dag(left, maximum)
    right_graph, _ = decode_expr_dag(right, maximum)
    return left_graph == right_graph


def canonical_relative(name):
    require(isinstance(name, str) and name and "\\" not in name, "Invalid relative path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name
            and all(part not in ("", ".", "..") for part in name.split("/")),
            "Unsafe or noncanonical relative path: " + name)
    return path


def canonical_absolute(name):
    require(isinstance(name, str) and "\\" not in name, "Invalid absolute path")
    path = PurePosixPath(name)
    require(path.is_absolute() and path.as_posix() == name
            and all(part not in ("", ".", "..") for part in name.split("/")[1:]),
            "Unsafe or noncanonical absolute path: " + name)
    return path


def inside(path, prefix):
    path, prefix = canonical_absolute(path), canonical_absolute(prefix)
    try:
        return path.relative_to(prefix).as_posix()
    except ValueError as error:
        raise VerificationError("Path outside expected namespace: " + str(path)) from error


def root_stem(module):
    require(isinstance(module, str) and MODULE.fullmatch(module), "Invalid module")
    return module.replace(".", "/")


def owned_family(path, roots):
    parts = PurePosixPath(path).parts
    for module in roots:
        stem = PurePosixPath(root_stem(module))
        n = len(stem.parts)
        if len(parts) >= n and tuple(parts[-n:-1]) == stem.parts[:-1] \
                and parts[-1].startswith(stem.name + "."):
            return module
    return None


def read_bounded(path, maximum):
    with Path(path).open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(len(raw) <= maximum, "Oversized required file: " + str(path))
    return raw


class EvidenceStore:
    """Budget all retained bytes; never silently truncate a required record."""
    def __init__(self, path, limit):
        self.path = Path(path)
        self.path.mkdir(parents=True, exist_ok=False)
        self.limit, self.bytes = limit, 0
        self.files = {}

    def put(self, name, raw):
        canonical_relative(name)
        require(name not in self.files, "Repeated evidence path: " + name)
        require(self.bytes + len(raw) <= self.limit, "Retained evidence budget exceeded")
        target = self.path / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        self.bytes += len(raw)
        self.files[name] = {"bytes": len(raw), "sha256": sha(raw)}
        return target

    def json(self, name, value):
        return self.put(name, encoded(value))


def validate_request(request, inventory_raw):
    require(request.get("enabled") is True,
            "Execution disabled: supply a separately reviewed, fully bound request")
    require(request.get("repository") == {"full_name": REPO, "id": REPO_ID},
            "Unexpected repository")
    require(request.get("action") == ACTION, "Unexpected action")
    require(sha(inventory_raw) == INVENTORY_SHA, "Independent expected-head inventory changed")
    inventory = decode_json(inventory_raw)
    scope = request["expected_scope"]
    implementations, audits = scope["implementation_roots"], scope["audits"]
    roots = sorted(implementations + audits)
    require(len(implementations) == 37 and len(audits) == 6 and len(roots) == 43
            and len(set(roots)) == 43, "Wrong exact43 contribution scope")
    require(set(audits) == set(AUDIT_COUNTS), "Wrong six audit modules")
    require(scope["sorted_plan_roots"] == roots and scope["base"] is None
            and scope["comparison_base"] is None and scope["whole_project"] is False
            and scope["changed_paths"] == [], "Unexpected plan route")
    require(scope["required_checks"] == 70 and scope["distinct_required_heads"] == 67,
            "Expected-head totals differ")
    pins = request["unchanged_sources"]["git_blobs"]
    expected_paths = {root_stem(m) + ".lean" for m in roots} | set(CONFIGS) \
        | set(CONTROLLERS) | {".github/workflows/lean-ci.yml", MANIFEST}
    require(set(pins) == expected_paths and len(pins) == 50, "Wrong50 source pin set")
    require(all(HEX40.fullmatch(value) for value in pins.values()), "Malformed source blob")
    require(all(pins[path] == value for path, value in CONTROLLERS.items()),
            "Controller/gate differs from reviewed schema")
    require(request["unchanged_sources"]["commit"] == request["reviewed_proof_source"]
            and HEX40.fullmatch(request["reviewed_proof_source"]), "Wrong proof source binding")
    formats = request["audit_inventory"]["formats"]
    require(len(formats) == 6 and {x["module"] for x in formats} == set(audits),
            "Wrong audit-format inventory")
    by_audit = {x["module"]: x for x in inventory["audits"]}
    require(set(by_audit) == set(audits), "Independent audit inventory differs")
    total_heads, origins = [], []
    for fmt in formats:
        module = fmt["module"]
        expr_dag_format(fmt)
        count_origins, count_heads = AUDIT_COUNTS[module]
        heads = by_audit[module]["heads"]
        require(fmt["audit_git_blob"] == by_audit[module]["sha"]
                == pins[root_stem(module) + ".lean"], "Auditor blob differs: " + module)
        require(len(fmt["expected_origins"]) == count_origins
                and len(set(fmt["expected_origins"])) == count_origins
                and len(heads) == fmt["expected_required_checks"] == count_heads,
                "Audit scope count differs: " + module)
        require(set(fmt["required_origins"]) == {h["name"] for h in heads}
                and set(fmt["required_origins"].values()) <= set(fmt["expected_origins"]),
                "Required-head owner map differs")
        total_heads += [h["name"] for h in heads]
        origins += fmt["expected_origins"]
    require(len(origins) == 38 and set(origins) == set(implementations),
            "Incomplete actual-origin coverage")
    require(len(total_heads) == 70 and len(set(total_heads)) == 67
            and set(total_heads) == set(inventory["distinct_heads"]),
            "Wrong70/67 expected-head inventory")
    require(set(request["audit_inventory"]["recursive_axioms_allowed"]) == STD3,
            "Axiom allowance changed")
    compiler = request["expected_compiler"]
    require(compiler["compiler_sha256"] == "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
            and compiler["abi"] == "46bc52e7df9951794fac271d46a5013a"
            and compiler["warning_as_error"] is True and compiler["threads"] == 1
            and compiler["memory_mib"] == 10000, "Reviewed native compiler policy differs")
    provider = request["provider_to_bind"]
    for field in ("run_id", "run_attempt", "job_id", "artifact_id", "artifact_bytes",
                  "checkpoint_tar_bytes", "checkpoint_file_count", "workflow_id"):
        require(type(provider.get(field)) is int and provider[field] > 0,
                "Missing positive provider binding: " + field)
    for field in ("actual_workflow_commit", "actual_workflow_git_blob", "compiled_checkout"):
        require(isinstance(provider.get(field), str) and HEX40.fullmatch(provider[field]),
                "Missing exact workflow/checkout binding: " + field)
    for field in ("artifact_sha256", "checkpoint_tar_sha256"):
        require(isinstance(provider.get(field), str) and HEX64.fullmatch(provider[field]),
                "Missing exact archive binding: " + field)
    require(provider["compiled_checkout"] == provider["actual_workflow_commit"],
            "Dedicated workflow must compile its own exact checkout")
    require(provider["event"] == "push" and provider["workflow_id"] == 448439328
            and provider["workflow_path"] == ".github/workflows/relative-parameter-fredholm-validation-23c584.yml"
            and provider["branch"] == "codex/23c584-parameter-fredholm-validation43",
            "Wrong dedicated producer workflow")
    require(provider["artifact_name"] == "lean-checkpoint-" + str(provider["run_attempt"]),
            "Artifact does not name exact attempt")
    require(isinstance(provider["run_tag"], str) and provider["run_tag"].isdigit(),
            "Missing exact controller run tag")
    workspace = str(canonical_absolute(provider["producer_workspace_prefix"]))
    require(provider["producer_state_prefix"] == workspace + "/.lean-ci",
            "Unexpected state namespace")
    canonical_absolute(provider["native_compiler_path"])
    limits = request["bounds"]
    ceilings = {
        "downloaded_zip_bytes": 12 * 1024**3, "compressed_checkpoint_bytes": 12 * 1024**3,
        "unpacked_regular_member_bytes": 64 * 1024**3, "checkpoint_marker_bytes": 32 * 1024**2,
        "individual_metadata_json_bytes": 64 * 1024**2, "individual_full_audit_record_bytes": 64 * 1024**2,
        "individual_full_log_bytes": 256 * 1024**2, "retained_evidence_total_bytes": 512 * 1024**2,
        "diagnostic_context_total_bytes": 1024**2,
    }
    for key, ceiling in ceilings.items():
        require(type(limits.get(key)) is int and 0 < limits[key] <= ceiling,
                "Unreviewed receiver bound: " + key)
    require(provider["artifact_bytes"] <= limits["downloaded_zip_bytes"]
            and provider["checkpoint_tar_bytes"] <= limits["compressed_checkpoint_bytes"],
            "Bound artifact exceeds transport policy")
    return inventory


def logical_lines(stream, maximum):
    """Complete logical lines with exact byte spans; no diagnostic-prefix truncation."""
    offset, pending = 0, bytearray()
    while block := stream.read(65536):
        pending.extend(block)
        while True:
            end = pending.find(b"\n")
            if end < 0:
                require(len(pending) <= maximum, "Oversized complete audit line")
                break
            end += 1
            require(end <= maximum, "Oversized complete audit line")
            raw = bytes(pending[:end])
            del pending[:end]
            yield offset, offset + end, raw
            offset += end
    if pending:
        require(len(pending) <= maximum, "Oversized complete audit line")
        yield offset, offset + len(pending), bytes(pending)


def audit_events(stream, fmt, maximum):
    """Yield full messages and the complete Compact TYPE DAG, retaining raw spans."""
    tags = {fmt["row_tag"]: "declaration", fmt["origin_tag"]: "origin"}
    if fmt.get("summary_tag"):
        tags[fmt["summary_tag"]] = "summary"
    if fmt.get("type_tag"):
        tags[fmt["type_tag"]] = "type"
    pending_type = None
    for start, end, raw in logical_lines(stream, maximum):
        try:
            text = ANSI.sub("", raw.decode("utf-8")).rstrip("\r\n")
        except UnicodeError as error:
            raise VerificationError("Invalid UTF-8 in full audit log") from error
        content = INFO_PREFIX.sub("", text, count=1)
        matched = next((tag for tag in tags if content.startswith(tag + " ")), None)
        require(not DIAGNOSTIC.match(text), "Compiler error/warning in complete audit log")
        require(matched is not None or not content.startswith("RELATIVE_"),
                "Unknown or foreign audit-message boundary")
        if pending_type is not None:
            if matched is None:
                require(not DIAGNOSTIC.match(text), "Diagnostic interrupted complete Compact TYPE")
                pending_type["raw"].extend(raw)
                pending_type["parts"].append(text)
                pending_type["end_byte"] = end
                require(len(pending_type["raw"]) <= maximum, "Oversized complete Compact TYPE")
                continue
            result = pending_type
            pending_type = None
            result["value"] = "\n".join(result.pop("parts"))
            result["raw_sha256"] = sha(result.pop("raw"))
            require(result["value"].strip(), "Empty Compact terminal type")
            yield result
        if matched is None:
            # Unknown or prefixed audit tags are not silently discarded.
            require(not re.match(r"RELATIVE_(?:RAW_SECTION|COMPACT_FREDHOLM|MOVING_SECTION|COMPACT_SELECTED|COMPACT_CYLINDRICAL|ACTIVE_MOVING)_", content),
                    "Unrecognized actual audit message")
            continue
        payload = content[len(matched) + 1:]
        event = {"event": tags[matched], "tag": matched, "start_byte": start,
                 "end_byte": end, "raw_sha256": sha(raw)}
        if tags[matched] == "type":
            pending_type = {**event, "raw": bytearray(raw), "parts": [payload]}
            continue
        if tags[matched] == "origin" and fmt.get("origin_encoding", "").startswith("plain"):
            match = re.fullmatch(r"(JainFirst[\w.']+): ([0-9]+)", payload)
            require(match is not None, "Malformed complete Compact origin line")
            event["value"] = {"module": match.group(1), "declarations": int(match.group(2))}
        else:
            event["value"] = decode_json(payload)
            require(isinstance(event["value"], dict), "Audit message is not a JSON object")
        yield event
    require(pending_type is None, "Truncated Compact TYPE: no following audit boundary")


def check_audit(log_path, fmt, expected, maximum):
    expr_dag_format(fmt)
    with Path(log_path).open("rb") as stream:
        events = list(audit_events(stream, fmt, maximum))
    declarations = [x for x in events if x["event"] == "declaration"]
    origins = [x["value"] for x in events if x["event"] == "origin"]
    summaries = [x["value"] for x in events if x["event"] == "summary"]
    type_events = [x for x in events if x["event"] == "type"]
    names = [x["value"].get("name") for x in declarations]
    require(all(isinstance(n, str) and n for n in names)
            and len(names) == len(set(names)), "Duplicate or malformed actual declaration inventory")
    require([x.get("module") for x in origins] == fmt["expected_origins"],
            "Missing, duplicate, or reordered origin inventory")
    require(len(summaries) == (1 if fmt.get("summary_tag") else 0), "Missing/duplicate audit summary")
    required = {h["name"]: h for h in expected["heads"]}
    by_name = {x["value"]["name"]: x for x in declarations}
    require(set(required) <= set(by_name), "Missing expected required head")
    observed_axioms, all_private, all_exported = set(), 0, 0
    compact = fmt["module"].endswith(".CompactAudit")
    required_only = fmt["module"].endswith((".RawSectionAudit", ".MovingAudit"))
    dag_summaries = {}
    kinds = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
    for event in declarations:
        row = event["value"]
        require(row.get("module") in fmt["expected_origins"], "Unexpected actual declaration origin")
        require(type(row.get("private")) is bool, "Missing privacy observation")
        axioms = row.get("axioms")
        require(isinstance(axioms, list) and all(isinstance(a, str) for a in axioms)
                and len(axioms) == len(set(axioms)) and set(axioms) <= STD3,
                "Unexpected recursive axiom")
        observed_axioms.update(axioms)
        all_private += row["private"]
        if "exported" in row:
            require(type(row["exported"]) is bool, "Invalid exported observation")
            all_exported += row["exported"]
        if "required_public" in row:
            require(row["required_public"] is (row["name"] in required),
                    "Required-public inventory differs")
        if not compact:
            require(row.get("kind") in kinds and type(row.get("required_public")) is bool,
                    "Incomplete declaration kind/public record")
        if required_only:
            require("required_type" in row and (row["required_type"] is None if row["name"] not in required
                    else isinstance(row["required_type"], str) and bool(row["required_type"].strip())),
                    "Incomplete required expression DAG declaration record")
        elif not compact:
            require(isinstance(row.get("type"), str) and type(row.get("exported")) is bool
                    and isinstance(row.get("level_parameters"), list)
                    and all(isinstance(v, str) for v in row["level_parameters"])
                    and type(row.get("type_fingerprint")) is int and row["type_fingerprint"] >= 0,
                    "Incomplete full typed declaration record")
        for field in ("required_type", "type", "definition_body"):
            if field in row and not (field == "required_type" and row[field] is None):
                _, dag_summaries[(row["name"], field)] = decode_expr_dag(row[field], maximum)
    for origin in origins:
        rows = [e["value"] for e in declarations if e["value"]["module"] == origin["module"]]
        require(rows and origin.get("declarations") == len(rows), "Incomplete actual-origin inventory")
        for field in ("private", "exported"):
            if field in origin:
                require(origin[field] == sum(row[field] for row in rows), "Origin count differs: " + field)
        if "required_public" in origin:
            require(origin["required_public"] == sum(n in required for n in [r["name"] for r in rows]),
                    "Origin required-head count differs")
        if "allowed_axioms" in origin:
            require(set(origin["allowed_axioms"]) == STD3, "Origin axiom allowance differs")
        if "distinct_axioms" in origin:
            require(set(origin["distinct_axioms"]) == set().union(*(set(row["axioms"]) for row in rows)),
                    "Origin axiom union differs")
    if summaries:
        summary = summaries[0]
        require(summary.get("origins", summary.get("modules")) == len(origins)
                and summary.get("declarations") == len(declarations)
                and summary.get("required_public") == len(required)
                and set(summary.get("distinct_axioms", [])) == observed_axioms,
                "Audit summary does not match complete records")
        if "private" in summary:
            require(summary["private"] == all_private, "Summary private count differs")
        if "exported" in summary:
            require(summary["exported"] == all_exported, "Summary exported count differs")
        if "allowed_axioms" in summary:
            require(set(summary["allowed_axioms"]) == STD3, "Summary axiom allowance differs")
    require(len(type_events) == (1 if compact else 0), "Wrong full terminal TYPE inventory")
    if compact:
        type_index = events.index(type_events[0])
        require(type_index > 0 and events[type_index - 1]["event"] == "declaration"
                and events[type_index - 1]["value"]["name"] == expected["heads"][0]["name"],
                "Compact TYPE is not attached to its required theorem row")
        _, compact_dag = decode_expr_dag(type_events[0]["value"], maximum)
    body_names = {e["value"]["name"] for e in declarations if "definition_body" in e["value"]}
    expected_bodies = {h["name"] for h in expected["heads"] if h["kind"] == "definition"} \
        if fmt["module"].endswith(".MovingRegularAttachmentAudit") else set()
    require(body_names == expected_bodies, "Complete definition-body inventory differs")
    contracts = []
    for name, head in required.items():
        event, row = by_name[name], by_name[name]["value"]
        require(row["module"] == fmt["required_origins"][name] and row["private"] is False,
                "Required head origin/privacy differs")
        if not compact:
            require(row.get("kind") == head["kind"] and row.get("required_public") is True,
                    "Required head kind/public marker differs")
            if "exported" in row:
                require(row["exported"] is True, "Required head is not exported")
        value = type_events[0]["value"] if compact else row.get("required_type", row.get("type"))
        require(isinstance(value, str) and value.strip(), "Missing complete required type")
        record = {"audit": fmt["module"], "head": name, "actual_origin": row["module"],
                  "expected_kind": head["kind"], "type_encoding": fmt["type_encoding"],
                  "complete_type": value, "complete_declaration_record": row,
                  "type_dag": compact_dag if compact else dag_summaries[
                      (name, "required_type" if required_only else "type")],
                  "raw_span": {k: v for k, v in (type_events[0] if compact else event).items() if k != "value"}}
        if compact:
            record["kind_and_visibility_attestation"] = "checks in pinned compiled CompactAudit source"
        elif "exported" not in row:
            record["visibility_attestation"] = "publicEnv check in pinned compiled auditor source"
        if fmt["module"].endswith(".MovingRegularAttachmentAudit") and head["kind"] == "definition":
            require("definition_body" in row, "Missing active-selector complete definition body")
            record["complete_definition_body"] = row["definition_body"]
            record["definition_body_dag"] = dag_summaries[(name, "definition_body")]
        contracts.append(record)
    return {"audit": fmt["module"], "events": events, "contracts": contracts,
            "origin_count": len(origins), "declaration_count": len(declarations),
            "private_count": all_private, "axioms": sorted(observed_axioms)}


def verify_borrowed(inherited, roots, fresh, workspace):
    require(inherited.get("owned_roots") == roots and inherited.get("inputs_stable") is True
            and inherited.get("acceptance") == "dependency-progress-only",
            "Wrong or unstable inherited namespace")
    borrowed = inherited.get("borrowed")
    require(isinstance(borrowed, dict), "Missing complete borrowed-input map")
    for destination, row in borrowed.items():
        relative = inside(destination, fresh)
        source_relative = inside(row["source"], workspace + "/.lake/build/lib/lean")
        require(relative == source_relative and owned_family(relative, roots) is None,
                "Owned output family leaked into borrowed namespace")
        require(HEX64.fullmatch(row["sha256"]), "Invalid borrowed-input hash")
    return borrowed


def verify_imports(imports, roots, fresh, outputs, borrowed):
    """Owned hashes are tied to earlier exact fresh paths, never digest-only matches."""
    require(isinstance(imports, dict), "Missing complete import map")
    fresh_owned = {}
    for path, digest in imports.items():
        canonical_absolute(path)
        require(isinstance(digest, str) and HEX64.fullmatch(digest), "Invalid import digest")
        module = owned_family(path, roots)
        if module is not None:
            relative = inside(path, fresh)
            require(outputs.get("strict/" + relative) == digest,
                    "Owned import is cached, future, missing, or has different bytes: " + path)
            fresh_owned[path] = digest
        elif path.startswith(fresh + "/"):
            require(path in borrowed and borrowed[path]["sha256"] == digest,
                    "Unrecorded borrowed project import: " + path)
    return fresh_owned




class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class GitHub:
    """Fixed-repository GET only. Signed downloads never receive the API token."""
    def __init__(self, token, maximum_json):
        require(bool(token), "GH_TOKEN is required for authenticated provider reads")
        self.token, self.maximum_json = token, maximum_json
        self.opener = urllib.request.build_opener(NoRedirect())

    def request(self, path):
        require(path.startswith("/repos/" + REPO + "/"), "API request escaped fixed repository")
        return urllib.request.Request("https://api.github.com" + path, method="GET", headers={
            "Authorization": "Bearer " + self.token,
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "relative-parameter-fredholm-evidence-23c584",
        })

    def json(self, path):
        with self.opener.open(self.request(path), timeout=60) as response:
            raw = response.read(self.maximum_json + 1)
        require(len(raw) <= self.maximum_json, "Oversized provider metadata")
        return decode_json(raw)

    def source(self, path, ref):
        canonical_relative(path)
        require(HEX40.fullmatch(ref), "Source ref is not immutable")
        data = self.json("/repos/" + REPO + "/contents/"
                         + urllib.parse.quote(path, safe="/") + "?ref=" + ref)
        require(data.get("type") == "file" and data.get("encoding") == "base64",
                "Unexpected GitHub source format: " + path)
        try:
            raw = base64.b64decode("".join(data["content"].split()), validate=True)
        except (ValueError, KeyError) as error:
            raise VerificationError("Invalid source encoding") from error
        require(blob_sha(raw) == data.get("sha") and len(raw) == data.get("size"),
                "Git source byte binding differs: " + path)
        return raw, data["sha"]

    def download_artifact(self, provider, target):
        path = f"/repos/{REPO}/actions/artifacts/{provider['artifact_id']}/zip"
        try:
            response = self.opener.open(self.request(path), timeout=60)
            response.close()
            raise VerificationError("Expected artifact redirect")
        except urllib.error.HTTPError as error:
            require(error.code in (301, 302, 303, 307, 308), "Artifact redirect failed")
            signed = error.headers.get("Location")
        parsed = urllib.parse.urlparse(signed or "")
        require(parsed.scheme == "https" and parsed.hostname and not parsed.username
                and not parsed.password, "Unsafe artifact location")
        digest, size = hashlib.sha256(), 0
        # A fresh unauthenticated request; do not log the signed URL.
        created = False
        try:
            with urllib.request.urlopen(urllib.request.Request(signed, method="GET"), timeout=60) as source:
                with Path(target).open("xb") as destination:
                    created = True
                    while block := source.read(CHUNK):
                        size += len(block)
                        require(size <= provider["artifact_bytes"], "Artifact exceeds exact provider size")
                        digest.update(block)
                        destination.write(block)
            require(size == provider["artifact_bytes"] and digest.hexdigest() == provider["artifact_sha256"],
                    "Complete provider ZIP byte digest differs")
        except Exception:
            if created:
                Path(target).unlink()
            raise


def authenticate_provider(api, request, store):
    p = request["provider_to_bind"]
    run = api.json(f"/repos/{REPO}/actions/runs/{p['run_id']}")
    attempt = api.json(f"/repos/{REPO}/actions/runs/{p['run_id']}/attempts/{p['run_attempt']}")
    job = api.json(f"/repos/{REPO}/actions/jobs/{p['job_id']}")
    artifact = api.json(f"/repos/{REPO}/actions/artifacts/{p['artifact_id']}")
    for value in (run, attempt):
        require(value.get("id") == p["run_id"]
                and value.get("repository", {}).get("id") == REPO_ID
                and value.get("repository", {}).get("full_name") == REPO
                and value.get("head_sha") == p["actual_workflow_commit"]
                and value.get("head_branch") == p["branch"]
                and value.get("event") == p["event"]
                and value.get("workflow_id") == p["workflow_id"]
                and value.get("path") == p["workflow_path"], "Run/attempt producer binding differs")
    require(attempt.get("run_attempt") == p["run_attempt"]
            and attempt.get("status") == "completed" and attempt.get("conclusion") == "success",
            "The exact producer attempt did not complete successfully")
    jobs, page, total = [], 1, None
    while total is None or len(jobs) < total:
        data = api.json(f"/repos/{REPO}/actions/runs/{p['run_id']}/attempts/{p['run_attempt']}"
                        f"/jobs?per_page=100&page={page}")
        require(type(data.get("total_count")) is int and 0 < data["total_count"] <= 10000,
                "Invalid or oversized attempt-job inventory")
        if total is None:
            total = data["total_count"]
        require(data["total_count"] == total and data.get("jobs"), "Unstable/incomplete attempt-job inventory")
        jobs.extend(data["jobs"])
        page += 1
        require(len(jobs) <= total, "Duplicate or excessive attempt jobs")
    require(len({x["id"] for x in jobs}) == total, "Duplicate attempt job identifiers")
    matches = [x for x in jobs if x["id"] == p["job_id"]]
    require(len(matches) == 1, "Selected job does not belong to exact attempt")
    for value in (job, matches[0]):
        require(value.get("id") == p["job_id"] and value.get("run_id") == p["run_id"]
                and value.get("head_sha") == p["actual_workflow_commit"]
                and value.get("name") == "lean" and value.get("status") == "completed"
                and value.get("conclusion") == "success", "Selected exact job did not pass")
        if "run_attempt" in value:
            require(value["run_attempt"] == p["run_attempt"], "Job attempt differs")
    for step_name in ("Verify the exact proof parent and owned source blobs",
                      "Plan exactly the owned contribution",
                      "Restore authenticated failed-build dependency progress",
                      "Incremental build and scoped fresh checks", "Upload checkpoint"):
        matches = [x for x in job.get("steps", []) if x.get("name") == step_name]
        require(len(matches) == 1 and matches[0].get("status") == "completed"
                and matches[0].get("conclusion") == "success", "Required producer step did not pass: " + step_name)
    require(artifact.get("id") == p["artifact_id"] and artifact.get("name") == p["artifact_name"]
            and artifact.get("size_in_bytes") == p["artifact_bytes"]
            and artifact.get("digest") == "sha256:" + p["artifact_sha256"]
            and artifact.get("expired") is False
            and artifact.get("workflow_run", {}).get("id") == p["run_id"]
            and artifact.get("workflow_run", {}).get("head_sha") == p["actual_workflow_commit"],
            "Artifact does not match exact provider binding")
    if "repository_id" in artifact["workflow_run"]:
        require(artifact["workflow_run"]["repository_id"] == REPO_ID, "Artifact repository differs")
    for name, value in (("run", run), ("attempt", attempt), ("job", job),
                        ("attempt-jobs", jobs), ("artifact", artifact)):
        store.json("metadata/" + name + ".json", value)
    return artifact


def bind_sources(api, request, store):
    p, proof = request["provider_to_bind"], request["reviewed_proof_source"]
    checkout = p["compiled_checkout"]
    commit = api.json(f"/repos/{REPO}/git/commits/{checkout}")
    require(commit.get("sha") == checkout
            and [x["sha"] for x in commit.get("parents", [])] == [proof],
            "Compiled workflow does not have exact reviewed proof parent")
    compare = api.json(f"/repos/{REPO}/compare/{proof}...{checkout}")
    require(compare.get("status") == "ahead" and compare.get("ahead_by") == 1
            and compare.get("behind_by") == 0 and compare.get("total_commits") == 1
            and compare.get("merge_base_commit", {}).get("sha") == proof
            and len(compare.get("files", [])) == 1
            and compare["files"][0].get("filename") == p["workflow_path"],
            "Compiled workflow has unreviewed changes outside dedicated recipe")
    workflow, workflow_blob = api.source(p["workflow_path"], checkout)
    require(workflow_blob == p["actual_workflow_git_blob"], "Actual workflow blob differs")
    store.put("proof-source/" + p["workflow_path"], workflow)
    store.json("metadata/workflow-commit.json", commit)
    store.json("metadata/workflow-only-comparison.json", compare)
    bindings = {}
    for path, expected_blob in sorted(request["unchanged_sources"]["git_blobs"].items()):
        raw, current_blob = api.source(path, checkout)
        proof_raw, proof_blob = api.source(path, proof)
        require(raw == proof_raw and current_blob == proof_blob == expected_blob,
                "Compiled checkout changed pinned source: " + path)
        store.put("proof-source/" + path, raw)
        bindings[path] = {"git_blob": current_blob, "sha256": sha(raw), "bytes": len(raw)}
    manifest = decode_json((store.path / "proof-source" / MANIFEST).read_bytes())
    scope = request["expected_scope"]
    require(manifest == {"action": ACTION, "roots": scope["implementation_roots"], "audits": scope["audits"]},
            "Compiled contribution manifest differs")
    require({path: bindings[path]["sha256"] for path in CONFIGS}
            == request["expected_compiler"]["configuration_sha256"], "Configuration bytes differ")
    # Keep the independent full source-review documents distinct from compiler acceptance.
    review = request["reviewed_contracts"]
    for row in review["final_active_selector_review_files"]:
        raw, git_blob = api.source(row["path"], review["final_active_selector_review_commit"])
        require(git_blob == row["git_blob"] and len(raw) == row["bytes"],
                "Independent source-review binding differs")
        store.put("review-source/" + row["path"], raw)
    store.json("source-bindings.json", bindings)
    return bindings


class HashReader:
    def __init__(self, stream, maximum):
        self.stream, self.maximum = stream, maximum
        self.digest, self.bytes = hashlib.sha256(), 0

    def read(self, size=-1):
        require(size >= 0, "Unbounded compressed archive read requested")
        raw = self.stream.read(size)
        self.bytes += len(raw)
        require(self.bytes <= self.maximum, "Compressed checkpoint exceeds exact bound")
        self.digest.update(raw)
        return raw


class DiagnosticCapture:
    """Derived short context only; never used by the complete audit parser."""
    def __init__(self, maximum):
        self.maximum, self.records, self.seen = maximum, [], 0
        self.truncated = False
        self.log, self.line, self.prefix, self.long_line = None, 0, bytearray(), False
        self.following, self.current = 0, None

    def start(self, log):
        self.finish()
        self.log, self.line, self.prefix, self.long_line = log, 0, bytearray(), False
        self.following, self.current = 0, None

    def feed(self, block):
        for part in block.splitlines(keepends=True):
            remaining = 16384 - len(self.prefix)
            self.prefix.extend(part[:max(0, remaining)])
            self.long_line = self.long_line or len(part) > remaining
            if part.endswith(b"\n"):
                self._line()

    def _line(self):
        self.line += 1
        text = ANSI.sub("", self.prefix.decode("utf-8", errors="replace")).rstrip("\r\n")
        match = DIAGNOSTIC.match(text)
        if match:
            self.seen += 1
            self.current = {"log": self.log, "logical_line": self.line,
                            "severity": match.group(1), "context": [], "truncated": False}
            self.records.append(self.current)
            self.following = 13
        if self.current is not None and self.following:
            self.current["context"].append(text[:4096])
            self.current["truncated"] |= self.long_line or len(text) > 4096
            self.following -= 1
        while len(encoded(self.result())) > self.maximum and self.records:
            self.records.pop()
            self.current, self.following, self.truncated = None, 0, True
        self.prefix.clear()
        self.long_line = False

    def finish(self):
        if self.prefix:
            self._line()

    def result(self):
        return {"schema": "fredholm-bounded-diagnostics-23c584/v1",
                "acceptance": "diagnostics-only; not complete audit evidence",
                "detected_headers": self.seen, "captured_headers": len(self.records),
                "capture_truncated": self.truncated, "records": self.records}


def verify_marker(marker, request):
    p, expected = request["provider_to_bind"], request["expected_compiler"]
    require(marker.get("schema") == SCHEMA and marker.get("source_commit") == p["compiled_checkout"]
            and marker.get("acceptance") == "cache-and-progress-only", "Checkpoint marker source/schema differs")
    producer = {
        "GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ID": str(p["run_id"]),
        "GITHUB_RUN_ATTEMPT": str(p["run_attempt"]), "GITHUB_EVENT_NAME": p["event"],
        "GITHUB_SHA": p["compiled_checkout"], "GITHUB_WORKFLOW_SHA": p["actual_workflow_commit"],
    }
    require(marker.get("producer") == producer, "Checkpoint exact producer differs")
    identity = marker.get("identity", {})
    require(identity.get("schema") == SCHEMA and identity.get("compiler_sha256") == expected["compiler_sha256"]
            and identity.get("platform") == expected["platform"] == "Linux"
            and identity.get("architecture") == expected["architecture"] == "x86_64"
            and identity.get("configuration") == expected["configuration_sha256"]
            and isinstance(identity.get("compiler_version"), str) and identity["compiler_version"]
            and isinstance(identity.get("lake_version"), str) and identity["lake_version"],
            "Checkpoint compiler/configuration identity differs")
    require(sha(json.dumps(identity, sort_keys=True).encode())[:32] == expected["abi"],
            "Checkpoint ABI differs")


def inspect_checkpoint(archive, request, store):
    p, limits = request["provider_to_bind"], request["bounds"]
    roots = request["expected_scope"]["sorted_plan_roots"]
    prefix = "runs/" + p["run_tag"] + "/"
    cache_prefix = "cache/" + request["expected_compiler"]["abi"] + "/"
    selected = {prefix + name for name in ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")}
    selected.update(prefix + "logs/" + m + ".log" for m in roots)
    marker, expected, seen, sizes, unpacked = None, None, set(), {}, 0
    diagnostics = DiagnosticCapture(limits["diagnostic_context_total_bytes"])
    with zipfile.ZipFile(archive) as outer:
        entries = outer.infolist()
        require(len(entries) == 2 and {x.filename for x in entries}
                == {"checkpoint.tar.gz", "checkpoint.sha256"}, "Unexpected/duplicate ZIP members")
        require(outer.getinfo("checkpoint.sha256").file_size <= 1024, "Oversized checksum text")
        checksum = outer.read("checkpoint.sha256").decode("ascii").split()
        require(checksum == [p["checkpoint_tar_sha256"], "checkpoint.tar.gz"], "Inner checksum differs")
        require(outer.getinfo("checkpoint.tar.gz").file_size == p["checkpoint_tar_bytes"],
                "Inner checkpoint size differs")
        with outer.open("checkpoint.tar.gz") as inner:
            reader = HashReader(inner, p["checkpoint_tar_bytes"])
            with tarfile.open(fileobj=reader, mode="r|gz") as tar:
                for info in tar:
                    canonical_relative(info.name)
                    require(info.isfile() and info.name not in seen, "Unsafe or duplicate checkpoint member")
                    seen.add(info.name)
                    require(type(info.size) is int and info.size >= 0, "Invalid archive member size")
                    unpacked += info.size
                    require(unpacked <= limits["unpacked_regular_member_bytes"], "Unpacked checkpoint limit exceeded")
                    body = tar.extractfile(info)
                    require(body is not None, "Missing regular member body")
                    if info.name == "checkpoint.json":
                        require(len(seen) == 1 and info.size <= limits["checkpoint_marker_bytes"],
                                "Invalid checkpoint marker position/size")
                        raw = body.read(info.size + 1)
                        require(len(raw) == info.size, "Incomplete marker body")
                        marker = decode_json(raw)
                        verify_marker(marker, request)
                        expected = marker.get("files_sha256")
                        require(isinstance(expected, dict) and len(expected) == p["checkpoint_file_count"]
                                and "checkpoint.json" not in expected, "Wrong checkpoint inventory")
                        for name, digest in expected.items():
                            canonical_relative(name)
                            require(isinstance(digest, str) and HEX64.fullmatch(digest),
                                    "Malformed checkpoint member digest")
                        store.put("metadata/checkpoint.json", raw)
                        continue
                    require(expected is not None and info.name in expected, "Unlisted checkpoint member")
                    require(info.name.startswith(cache_prefix) or info.name.startswith(prefix),
                            "Unexpected checkpoint namespace")
                    keep = info.name in selected
                    if keep:
                        maximum = limits["individual_full_log_bytes"] if "/logs/" in info.name \
                            else limits["individual_metadata_json_bytes"]
                        require(info.size <= maximum, "Oversized required complete evidence: " + info.name)
                    is_log = info.name.startswith(prefix + "logs/") and info.name.endswith(".log")
                    if is_log:
                        diagnostics.start(info.name)
                    retained = bytearray() if keep else None
                    digest, size = hashlib.sha256(), 0
                    while block := body.read(CHUNK):
                        digest.update(block)
                        size += len(block)
                        require(size <= info.size, "Archive member exceeds advertised size")
                        if retained is not None:
                            retained.extend(block)
                        if is_log:
                            diagnostics.feed(block)
                    if is_log:
                        diagnostics.finish()
                    require(size == info.size and digest.hexdigest() == expected[info.name],
                            "Checkpoint member byte hash differs: " + info.name)
                    sizes[info.name] = size
                    if keep:
                        store.put("progress/" + info.name[len(prefix):], bytes(retained))
            while reader.read(CHUNK):
                pass
            require(reader.bytes == p["checkpoint_tar_bytes"]
                    and reader.digest.hexdigest() == p["checkpoint_tar_sha256"],
                    "Complete inner archive byte hash differs")
    require(expected is not None and seen == set(expected) | {"checkpoint.json"},
            "Checkpoint file inventory is incomplete")
    require(selected <= seen, "Missing complete fresh receipts or owned-root logs")
    store.json("diagnostics.json", diagnostics.result())
    return {"marker": marker, "members": expected, "sizes": sizes,
            "unpacked_bytes": unpacked, "verified_file_count": len(expected)}


def verify_receipts(request, bindings, packet, store):
    p, scope, compiler = request["provider_to_bind"], request["expected_scope"], request["expected_compiler"]
    roots, audits = scope["sorted_plan_roots"], scope["audits"]
    prefix = "runs/" + p["run_tag"] + "/"
    workspace, state = p["producer_workspace_prefix"], p["producer_state_prefix"]
    fresh = state + "/" + prefix + "strict"
    progress = store.path / "progress"
    plan, summary, strict, inherited = [decode_json((progress / name).read_bytes()) for name in
        ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")]
    source_hashes = {m: bindings[root_stem(m) + ".lean"]["sha256"] for m in roots}
    expected_plan = {"schema": SCHEMA, "action": ACTION, "base": None, "comparison_base": None,
                     "source_commit": p["compiled_checkout"], "roots": roots, "audits": audits,
                     "whole_project": False, "source_sha256": source_hashes, "changed_paths": []}
    require(plan == expected_plan, "Complete explicit contribution plan differs")
    require(summary.get("schema") == SCHEMA and summary.get("plan") == plan
            and summary.get("identity") == packet["marker"]["identity"]
            and summary.get("exit_code") == 0 and summary.get("status") == "strict-roots-passed-review-required"
            and summary.get("acceptance") == "none", "Driver did not finish exact scoped fresh gate")
    require(strict.get("audits") == audits
            and strict.get("acceptance") == "compiler-results-only-independent-audit-review-required",
            "Strict audit scope/receipt label differs")
    records = strict.get("records")
    require(isinstance(records, list) and len(records) == 43
            and {r.get("module") for r in records} == set(roots), "Missing/duplicate strict roots")
    borrowed = verify_borrowed(inherited, roots, fresh, workspace)
    all_outputs, import_coverage = {}, {}
    cache_hash_counts = collections.Counter(d for name, d in packet["members"].items()
                                            if name.startswith("cache/"))
    formats = {f["module"]: f for f in request["audit_inventory"]["formats"]}
    for row in records:
        module = row["module"]
        require(row.get("status") == "passed" and row.get("exit_code") == 0
                and row.get("inputs_stable") is True
                and row.get("compiler_sha256") == compiler["compiler_sha256"]
                and row.get("source_sha256") == source_hashes[module], "Strict root did not pass stably: " + module)
        stem = root_stem(module)
        tail = ["-DwarningAsError=true", "-j1", "-M10000", "-o", fresh + "/" + stem + ".olean",
                "-i", fresh + "/" + stem + ".ilean", workspace + "/" + stem + ".lean"]
        require(row.get("command") == [state + "/toolchains/" + compiler["abi"] + "/bin/lean", *tail]
                and row.get("compiler_command") == [p["native_compiler_path"], *tail],
                "Exact native/gated compiler invocation differs")
        imports = row.get("imports_sha256")
        owned = verify_imports(imports, roots, fresh, all_outputs, borrowed)
        if module in formats:
            for origin in formats[module]["expected_origins"]:
                path = fresh + "/" + root_stem(origin) + ".olean"
                require(path in owned, "Audit did not read fresh owned implementation: " + origin)
        outputs = row.get("outputs_sha256")
        require(isinstance(outputs, dict)
                and {"strict/" + stem + ".olean", "strict/" + stem + ".ilean"} <= set(outputs),
                "Missing fresh native outputs: " + module)
        for name, digest in outputs.items():
            canonical_relative(name)
            require(name.startswith("strict/" + stem + ".") and name not in all_outputs
                    and packet["members"].get(prefix + name) == digest, "Fresh owned output hash/path differs")
        require(packet["members"].get(prefix + "logs/" + module + ".log") == row.get("log_sha256"),
                "Complete owned-root log hash differs")
        all_outputs.update(outputs)
        import_coverage[module] = {
            "recorded": len(imports), "exact_prior_owned_fresh": len(owned),
            "recorded_borrowed_exact_path": sum(path in borrowed for path in imports),
            "digest_present_in_verified_cache": sum(d in cache_hash_counts for d in imports.values()),
            "scope": "Cache digest membership is not exact source-path provenance. Compiler-distribution inputs are not reinstalled or recompiled by this receiver.",
        }
    archive_outputs = {name[len(prefix):]: digest for name, digest in packet["members"].items()
                       if name.startswith(prefix + "strict/")}
    require(archive_outputs == all_outputs, "Complete fresh output inventory differs")
    report = {"fresh_roots": len(records), "audits": len(audits), "outputs_sha256": all_outputs,
              "borrowed_count": len(borrowed), "owned_inherited_outputs": 0,
              "imports": import_coverage}
    store.json("fresh-provenance.json", report)
    return report


def verify_audits(request, inventory, store):
    expected = {a["module"]: a for a in inventory["audits"]}
    reports, all_contracts, origins = [], [], set()
    raw_inventories = []
    for fmt in request["audit_inventory"]["formats"]:
        module = fmt["module"]
        value = check_audit(store.path / "progress/logs" / (module + ".log"), fmt,
                            expected[module], request["bounds"]["individual_full_audit_record_bytes"])
        short = module.rsplit(".", 1)[1]
        store.json("audits/" + short + ".json", value["events"])
        store.json("contracts/" + short + ".json", value["contracts"])
        all_contracts.extend(value["contracts"])
        origins.update(fmt["expected_origins"])
        reports.append({k: v for k, v in value.items() if k not in ("events", "contracts")})
        if PREFIX + "RawSection" in fmt["expected_origins"]:
            rows = {e["value"]["name"]: e["value"] for e in value["events"]
                    if e["event"] == "declaration" and e["value"]["module"] == PREFIX + "RawSection"}
            raw_inventories.append(rows)
    require(len(raw_inventories) == 2 and set(raw_inventories[0]) == set(raw_inventories[1]),
            "Repeated RawSection actual-origin inventory differs")
    for name in raw_inventories[0]:
        left, right = raw_inventories[0][name], raw_inventories[1][name]
        for field in ("name", "module", "private", "kind", "axioms"):
            require(left[field] == right[field], "Repeated raw declaration observation differs")
    by_head = collections.defaultdict(list)
    for record in all_contracts:
        by_head[record["head"]].append(record)
    require(len(all_contracts) == 70 and len(by_head) == 67
            and origins == set(request["expected_scope"]["implementation_roots"]),
            "Incomplete final required-head/origin evidence")
    for name, rows in by_head.items():
        expected_audits = inventory["distinct_heads"][name]["audits"]
        require(sorted(r["audit"] for r in rows) == sorted(expected_audits),
                "Required head checked by wrong audits")
        if len(rows) > 1:
            require(all(equal_expr_dags(r["complete_type"], rows[0]["complete_type"],
                        request["bounds"]["individual_full_audit_record_bytes"]) for r in rows),
                    "Repeated full required type differs")
    index = {name: [{"audit": r["audit"], "origin": r["actual_origin"],
                    "complete_record": "contracts/" + r["audit"].rsplit(".", 1)[1] + ".json"}
                   for r in rows] for name, rows in sorted(by_head.items())}
    store.json("required-head-index.json", index)
    store.json("audit-summary.json", reports)
    return {"audits_verified": len(reports), "origin_checks": sum(r["origin_count"] for r in reports),
            "distinct_origins": len(origins), "required_checks_verified": len(all_contracts),
            "distinct_heads_verified": len(by_head)}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    # Disabled templates fail before credentials, filesystem output, or API access.
    request_raw = read_bounded(args.request, MAX_CONTROL)
    request = decode_json(request_raw)
    require(request.get("enabled") is True, "Execution disabled: template has no successful bound producer")
    inventory_path = args.request.parent / request["audit_inventory"]["path"]
    require(canonical_relative(request["audit_inventory"]["path"]).name == "expected-43-root-audit-heads.json",
            "Unexpected independent inventory path")
    inventory_raw = read_bounded(inventory_path, MAX_CONTROL)
    inventory = validate_request(request, inventory_raw)
    require(request["bounds"]["retained_evidence_total_bytes"] >= 4 * 1024**2,
            "Evidence budget must reserve bounded status/inventory space")
    store = EvidenceStore(args.output, request["bounds"]["retained_evidence_total_bytes"] - 2 * 1024**2)
    status = {"schema": "relative-parameter-fredholm-evidence-23c584/v1",
              "status": "incomplete-evidence", "mathematical_acceptance": "pending independent review",
              "provider_authenticated": False, "checkpoint_complete": False,
              "fresh_roots_verified": 0, "audits_verified": 0,
              "required_checks_verified": 0, "distinct_heads_verified": 0, "evidence_complete": False,
              "blueprint_status_change": False,
              "prior_dependency_baseline": {"verification": "not yet checked", "upstream_archive_replayed": False},
              "request_sha256": sha(request_raw),
              "receiver_sha256": sha(Path(__file__).read_bytes())}
    archive = store.path / "_transport-provider.zip"
    archive_complete = False
    try:
        require(not archive.exists(), "Temporary provider path already exists")
        store.put("verification-request.json", request_raw)
        store.put("expected-43-root-audit-heads.json", inventory_raw)
        api = GitHub(os.environ.get("GH_TOKEN"), request["bounds"]["individual_metadata_json_bytes"])
        authenticate_provider(api, request, store)
        status["provider_authenticated"] = True
        bindings = bind_sources(api, request, store)
        status["prior_dependency_baseline"] = {
            "verification": "independently reviewed pinned workflow and its successful authenticated-restore step",
            "workflow_commit": request["provider_to_bind"]["actual_workflow_commit"],
            "workflow_git_blob": request["provider_to_bind"]["actual_workflow_git_blob"],
            "restore_step": "Restore authenticated failed-build dependency progress",
            "upstream_archive_replayed": False,
        }
        api.download_artifact(request["provider_to_bind"], archive)
        archive_complete = True
        packet = inspect_checkpoint(archive, request, store)
        status["checkpoint_complete"] = True
        status["checkpoint_files_verified"] = packet["verified_file_count"]
        status["checkpoint_unpacked_bytes"] = packet["unpacked_bytes"]
        fresh = verify_receipts(request, bindings, packet, store)
        status["fresh_roots_verified"] = fresh["fresh_roots"]
        status.update(verify_audits(request, inventory, store))
        status["evidence_complete"] = True
        status["status"] = "evidence-consistent; independent mathematical review required"
        status["producer"] = request["provider_to_bind"]
        status["proof_source"] = request["reviewed_proof_source"]
        status["compiled_checkout"] = request["provider_to_bind"]["compiled_checkout"]
        code = 0
    except Exception as error:
        # Never stringify HTTP exceptions: they may contain a signed artifact URL.
        status["failure"] = str(error) if isinstance(error, VerificationError) else type(error).__name__
        code = 1
    finally:
        if archive_complete:
            archive.unlink()
        # Reserve a separate bounded failure/status report even if the evidence budget was exhausted.
        result = encoded(status)
        require(len(result) <= 64 * 1024, "Oversized verification status")
        (store.path / "verification.json").write_bytes(result)
        inventory_report = encoded({"complete_retained_files": store.files,
                                    "retained_bytes": store.bytes,
                                    "verification_sha256": sha(result)})
        require(len(inventory_report) <= 1024**2, "Oversized evidence inventory")
        (store.path / "evidence-files.json").write_bytes(inventory_report)
    print(json.dumps({key: status[key] for key in ("status", "evidence_complete",
          "fresh_roots_verified", "audits_verified", "required_checks_verified", "distinct_heads_verified")}))
    return code


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as error:
        print("FREDHOLM_EVIDENCE_NOT_RUN: " + str(error))
        raise SystemExit(2)
