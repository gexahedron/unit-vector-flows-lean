#!/usr/bin/env python3
"""Independently reconstruct literal Lean DAG evidence from an authenticated log.

This reader checks the emitted representation and audit accounting. It does not
recheck Lean's kernel, authenticate the enclosing build, or accept a theorem.
This separate V2 reader requires exactly seven origins and 24+1+1 payloads.
It rejects V1 wire schema and does not change the V1 reader's acceptance.
The source, original archive, output receipts and mathematical contract require
their separate reviews. No expression tree is expanded exponentially.
"""
from __future__ import annotations
import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import sys

PREFIX = b"RELATIVE_CONTINUATION_UNIVERSAL_"
SCHEMA = "relative-universal-kernel-expr-dag-metadata-free-v2"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KINDS = {"axiom", "definition", "theorem", "opaque", "quotient",
         "inductive", "constructor", "recursor"}
TABLES = ("string", "name", "level", "expr")
BINDERS = {"default", "implicit", "strictImplicit", "instImplicit"}
MAX_LINE = 16 * 1024 * 1024

EXPECTED_OWNERS = ['JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
 'JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
 'JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity',
 'JainFirst.Unconditional.RelativeContinuationUniversal.Section',
 'JainFirst.Unconditional.RelativeContinuationUniversal.Actual',
 'JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm',
 'JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients']
EXPECTED_REQUIRED = {'JainFirst.Pairwise.NativeRelativeContinuationUniversal.translatedDirectionSupport': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                       'definition'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.isCompact_translatedDirectionSupport': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                 'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.translatedDirectionSupport_subset_strip': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                    'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.mem_translatedDirectionSupport_of_core': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                   'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.effectiveDirection_eq_zero_off_support': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                   'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.exists_effectiveHamiltonianDirection_mem_closure_range': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                                   'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.fderiv_apply_of_affine_line': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                       'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.translatedData_parameter_line': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                         'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.translatedData_residual_parameter_line': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                                  'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.fderiv_neckGauge_relativeDirection': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                              'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.differentiableAt_neckGaugeResidual_of_coefficients': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                                              'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.parameterBlock_relative_readout': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                           'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.parameterBlock_relative_readout_of_spatialCoefficients': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                                                  'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_relativeContinuation_derivative': ('JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity',
                                                                                                       'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_joint_of_relative': ('JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity',
                                                                                         'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_joint_fderiv_of_relative': ('JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity',
                                                                                                'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.moving_section_surjective_of_fredholm': ('JainFirst.Unconditional.RelativeContinuationUniversal.Section',
                                                                                                  'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.retained_moving_section_surjective_of_fredholm': ('JainFirst.Unconditional.RelativeContinuationUniversal.Actual',
                                                                                                           'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.isFredholm_of_coprod_finiteDimensional': ('JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm',
                                                                                                   'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.retained_moving_section_surjective_of_geometricFredholm': ('JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm',
                                                                                                                    'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                            'inductive'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.sectionMap': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                                       'definition'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.section_onto_of_geometricFredholm': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                                                              'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.exists_retained_coefficientPacket_native_and_conditionalOnto': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                                                         'theorem')}
EXPECTED_SUPPLEMENTAL = {'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.mk': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                               'constructor')}
EXPECTED_DEFINITION_BODIES = {'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.sectionMap': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                                       'definition')}
ROLE_COUNTS = {"required_type": 24, "supplemental_type": 1, "definition_body": 1}
PAYLOAD_ROLES = ("required_type",) * 24 + ("supplemental_type", "definition_body")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def exact(obj, fields):
    require(type(obj) is dict and set(obj) == set(fields),
            f"Unexpected fields; expected {fields}, got {obj.keys() if type(obj) is dict else type(obj)}")

def unique_pairs(pairs):
    out = {}
    for k, v in pairs:
        require(k not in out, f"Duplicate JSON key {k!r}")
        out[k] = v
    return out

def parse(raw):
    def invalid(s):
        raise ValueError(f"Nonfinite JSON constant {s}")
    return json.loads(raw, object_pairs_hook=unique_pairs, parse_constant=invalid)

def nat(s):
    require(type(s) is str and re.fullmatch(r"0|[1-9][0-9]*", s) is not None,
            "Natural value is not a canonical decimal string")
    return int(s)

def count(x):
    require(type(x) is int and x >= 0, "Audit counter is not a natural JSON integer")
    return x

def same_json(a, b):
    """Compare JSON constructors literally, including Boolean versus number."""
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        return set(a) == set(b) and all(same_json(a[k], b[k]) for k in a)
    if type(a) is list:
        return len(a) == len(b) and all(same_json(x, y) for x, y in zip(a, b))
    return a == b

@dataclass(frozen=True, slots=True, eq=False)
class LiteralNode:
    table: str
    index: int
    tag: str
    fields: tuple

def name_text(node):
    """Unambiguous ASCII dotted form for expected public Lean declarations."""
    parts = []
    while node.tag != "anonymous":
        require(node.table == "name" and node.tag == "str", "Expected a string-component declaration Name")
        parent, text = node.fields
        require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", text) is not None,
                "Declaration Name needs an explicit structural comparison")
        parts.append(text)
        node = parent
    return ".".join(reversed(parts))

class Payload:
    def __init__(self, number, expected_role):
        self.number = number
        require(expected_role in ROLE_COUNTS, "Unknown expected payload role")
        self.expected_role = expected_role
        self.tables = {k: [] for k in TABLES}
        self.raw_tables = {k: [] for k in TABLES}
        self.tags = Counter()
        self.closed = False

    def ref(self, table, index):
        i = nat(index)
        require(i < len(self.tables[table]), f"Missing or forward {table} reference {i}")
        return self.tables[table][i]

    def decode(self, table, value, index):
        if table == "string":
            require(type(value) is str, "String-table value is not a string")
            return value
        require(type(value) is dict and type(value.get("tag")) is str, "Missing constructor tag")
        tag = value["tag"]
        require(tag != "mdata", "Metadata is forbidden")
        specs = {
          "name": {
            "anonymous": (), "str": (("parent", "name"), ("string", "string")),
            "num": (("parent", "name"), ("number", "nat"))},
          "level": {
            "zero": (), "succ": (("level", "level"),),
            "max": (("left", "level"), ("right", "level")),
            "imax": (("left", "level"), ("right", "level")),
            "param": (("name", "name"),), "mvar": (("name", "name"),)},
          "expr": {
            "bvar": (("index", "nat"),), "fvar": (("name", "name"),),
            "mvar": (("name", "name"),), "sort": (("level", "level"),),
            "const": (("name", "name"), ("levels", "levels")),
            "app": (("fn", "expr"), ("arg", "expr")),
            "lam": (("name", "name"), ("domain", "expr"), ("body", "expr"), ("binder", "binder")),
            "forallE": (("name", "name"), ("domain", "expr"), ("body", "expr"), ("binder", "binder")),
            "letE": (("name", "name"), ("type", "expr"), ("value", "expr"),
                     ("body", "expr"), ("nondep", "bool")),
            "natVal": (("value", "nat"),), "strVal": (("string", "string"),),
            "proj": (("name", "name"), ("index", "nat"), ("struct", "expr"))}}
        require(tag in specs[table], f"Unknown {table} constructor {tag}")
        spec = specs[table][tag]
        exact(value, ["tag"] + [field for field, _ in spec])
        args = []
        for field, typ in spec:
            v = value[field]
            if typ in TABLES:
                args.append(self.ref(typ, v))
            elif typ == "nat":
                args.append(nat(v))
            elif typ == "bool":
                require(type(v) is bool, "Expected Boolean field")
                args.append(v)
            elif typ == "binder":
                require(type(v) is str and v in BINDERS, "Unknown BinderInfo")
                args.append(v)
            elif typ == "levels":
                require(type(v) is list, "Constant universes are not an ordered array")
                args.append(tuple(self.ref("level", x) for x in v))
            else:
                raise ValueError("Internal field specification error")
        self.tags[(table, tag)] += 1
        return LiteralNode(table, index, tag, tuple(args))

    def add(self, row):
        exact(row, ["schema", "payload", "table", "id", "value"])
        require(not self.closed and row["schema"] == SCHEMA and nat(row["payload"]) == self.number,
                "Node schema/payload/state mismatch")
        table = row["table"]
        require(type(table) is str and table in TABLES, "Unknown table")
        index = nat(row["id"])
        require(index == len(self.tables[table]), "Node ID is not the next table index")
        value = self.decode(table, row["value"], index)
        self.tables[table].append(value)
        self.raw_tables[table].append(row["value"])

    def finish(self, root):
        exact(root, ["schema", "payload", "role", "owner", "declaration", "level_params",
                     "root", "counts", "metadata_free", "roundtrip"])
        require(not self.closed and root["schema"] == SCHEMA and nat(root["payload"]) == self.number,
                "Root schema/payload/state mismatch")
        require(root["role"] == self.expected_role and root["metadata_free"] is True and
                root["roundtrip"] == "Expr.equal", "Wrong root role or roundtrip gate")
        exact(root["counts"], TABLES)
        for k in TABLES:
            require(nat(root["counts"][k]) == len(self.tables[k]), f"Wrong {k} table count")
        owner = self.ref("name", root["owner"])
        declaration = self.ref("name", root["declaration"])
        require(type(root["level_params"]) is list, "Universe parameter order is absent")
        levels = tuple(self.ref("name", x) for x in root["level_params"])
        expr = self.ref("expr", root["root"])
        self.closed = True
        self.root = root
        self.owner = name_text(owner)
        self.declaration = name_text(declaration)
        self.level_params = levels
        self.expr = expr
        return self

    def report(self):
        # Keep the complete validated DAG on disk. Human summaries are additional,
        # never substitutes for the original rows or full reconstruction.
        binders = []
        cur = self.expr
        while cur.tag == "forallE":
            name, domain, body, binder = cur.fields
            binders.append({"name_id": name.index, "domain_expr_id": domain.index,
                            "binder": binder, "body_expr_id": body.index})
            cur = body
        return {"payload": self.number, "module": self.owner, "name": self.declaration,
                "role": self.expected_role,
                "counts": {k: len(v) for k, v in self.tables.items()},
                "constructors": {f"{k[0]}.{k[1]}": n for k, n in sorted(self.tags.items())},
                "root": self.root, "outer_forall_binders": binders,
                "conclusion_expr_id": cur.index}

def source_inventory(source):
    marker = "let scopes : Array (Name × Array (Name × String)) := #["
    require(source.count(marker) == 1, "Cannot locate the exact source scope inventory")
    region = source.split(marker, 1)[1].split("unless scopes.size", 1)[0]
    owners = []
    expected = {}
    current = None
    for line in region.splitlines():
        m = re.fullmatch(r"\s*\(`([^`]+), #\[", line)
        if m:
            current = m.group(1)
            require(current not in owners, "Repeated expected source owner")
            owners.append(current)
        h = re.search(r'\(`([^`]+), "([a-z]+)"\)', line)
        if h:
            name, kind = h.groups()
            require(current is not None and name not in expected, "Invalid expected head inventory")
            expected[name] = (current, kind)
    require(owners == EXPECTED_OWNERS and expected == EXPECTED_REQUIRED,
            "Reader is bound to the exact seven-origin/twenty-four-head source")
    require(source.count('"' + SCHEMA + '"') == 1, "Source lacks the exact V2 schema declaration")
    type_marker = "let supplementalTypes : Array (Name × Name × String) := #["
    body_marker = "let definitionBodies : Array (Name × Name) := #["
    require(source.count(type_marker) == source.count(body_marker) == 1,
            "Cannot locate exact supplemental source inventories")
    type_region = source.split(type_marker, 1)[1].split(body_marker, 1)[0]
    body_region = source.split(body_marker, 1)[1].split("unless supplementalTypes.size", 1)[0]
    type_entries = re.findall(r'\(`([^`\s,]+),\s*`([^`\s,]+), "([a-z]+)"\)', type_region)
    body_entries = re.findall(r'\(`([^`\s,]+),\s*`([^`\s,)]+)\)', body_region)
    require(len(type_entries) == len(body_entries) == 1, "Wrong supplemental inventory cardinality")
    supplemental = {name: (owner, kind) for name, owner, kind in type_entries}
    bodies = {name: (owner, "definition") for name, owner in body_entries}
    require(supplemental == EXPECTED_SUPPLEMENTAL and bodies == EXPECTED_DEFINITION_BODIES,
            "Supplemental constructor/body source identity mismatch")
    require(not (set(supplemental) & set(expected)) and set(bodies) <= set(expected),
            "Supplemental roles do not match the required-head boundary")
    return owners, expected, supplemental, bodies

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--log", type=Path, required=True)
    p.add_argument("--audit-source", type=Path, required=True)
    p.add_argument("--audit-sha256", required=True)
    p.add_argument("--log-sha256", required=True)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    require(__debug__, "Python -O is unsupported")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    source = a.audit_source.read_bytes()
    require(hashlib.sha256(source).hexdigest() == a.audit_sha256, "Audit source hash mismatch")
    owners, expected, supplemental, bodies = source_inventory(source.decode("utf-8"))
    require(not a.output.exists(), "Output directory must be new")
    a.output.mkdir(parents=True)
    payloads, rows, origins = [], [], []
    supplemental_rows, definition_rows = [], []
    seen_supplemental, seen_bodies = set(), set()
    phases = Counter()
    seen_names, seen_required = set(), set()
    current, pending, summary = None, None, None
    phase_state, active_owner, active_name, active_role = "before_inventory", None, None, None
    raw_hash = hashlib.sha256()
    offset, count_lines = 0, 0
    with a.log.open("rb") as f:
        while True:
            raw = f.readline(MAX_LINE + 1)
            if not raw:
                break
            require(len(raw) <= MAX_LINE and raw.endswith(b"\n"), "Incomplete or oversized physical log line")
            raw_hash.update(raw)
            count_lines += 1
            require(raw.startswith(PREFIX), f"Unrecognized compiler output at byte {offset}")
            offset += len(raw)
            tag, json_raw = raw[len(PREFIX):].split(b" ", 1)
            tag = tag.decode("ascii")
            obj = parse(json_raw)
            require(summary is None, "Output after terminal SUMMARY")
            if tag == "PHASE":
                require(type(obj) is dict and type(obj.get("phase")) is str, "Bad phase record")
                phase = obj["phase"]
                if phase in {"inventory", "inventory_complete"}:
                    exact(obj, ["phase"])
                    require((phase_state, phase) in {
                        ("before_inventory", "inventory"),
                        ("inventory", "inventory_complete")}, "Inventory phase order mismatch")
                    phase_state = "inventory" if phase == "inventory" else "idle"
                else:
                    exact(obj, ["phase", "module", "name"])
                    require(type(obj["module"]) is str and type(obj["name"]) is str,
                            "Phase owner/name must be strings")
                    if phase == "axioms":
                        require(phase_state == "idle" and len(origins) < len(owners) and
                                obj["module"] == owners[len(origins)] and obj["name"] not in seen_names,
                                "Axioms phase is out of declaration/origin order")
                        active_owner, active_name = obj["module"], obj["name"]
                        active_role = "required_type" if active_name in expected else None
                        phase_state = "kernel_type" if active_name in expected else "axioms_record"
                    elif phase in {"supplemental_type", "definition_body"}:
                        require(phase_state == "idle" and len(origins) == 7 and current is None and
                                pending is None and seen_required == set(expected),
                                "Supplemental phase before the complete original inventory")
                        name, owner = obj["name"], obj["module"]
                        if phase == "supplemental_type":
                            require(len(payloads) == 24 and not seen_supplemental and not seen_bodies and
                                    name in supplemental and owner == supplemental[name][0],
                                    "Constructor-type phase is out of order or has the wrong identity")
                        else:
                            require(len(payloads) == 25 and seen_supplemental == set(supplemental) and
                                    not seen_bodies and name in bodies and owner == bodies[name][0],
                                    "Definition-body phase is out of order or has the wrong identity")
                        active_owner, active_name, active_role = owner, name, phase
                        phase_state = "metadata_free_check"
                    else:
                        require(obj["module"] == active_owner and obj["name"] == active_name,
                                "Phase refers to a different declaration")
                        transitions = {"kernel_type": ("kernel_type", "metadata_free_check"),
                                       "metadata_free_check": ("metadata_free_check", "dag_encoding"),
                                       "dag_encoding": ("dag_encoding", "encoding"),
                                       "dag_roundtrip": ("encoding", "root")}
                        require(phase in transitions, "Unknown phase name")
                        before, after = transitions[phase]
                        require(phase_state == before, "Payload phase order mismatch")
                        if phase == "kernel_type":
                            require(active_role == "required_type", "Kernel-type phase has the wrong role")
                        if phase == "dag_roundtrip":
                            require(current is not None and current.tables["expr"],
                                    "Roundtrip phase before encoded expression")
                        phase_state = after
                phases[phase] += 1
            elif tag == "DAG_NODE":
                require(phase_state == "encoding" and pending is None,
                        "DAG node outside its encoding phase")
                if current is None:
                    require(len(payloads) < 26 and active_role == PAYLOAD_ROLES[len(payloads)],
                            "Payload role/count order mismatch")
                    current = Payload(len(payloads), active_role)
                current.add(obj)
            elif tag == "DAG_ROOT":
                require(phase_state == "root" and current is not None and pending is None,
                        "Root without unique open roundtrip payload")
                pending = current.finish(obj)
                require((pending.owner, pending.declaration) == (active_owner, active_name),
                        "Root provenance does not match its phase chain")
                current = None
                phase_state = {"required_type": "axioms_record",
                               "supplemental_type": "supplemental_record",
                               "definition_body": "definition_record"}[active_role]
            elif tag == "AXIOMS":
                require(phase_state == "axioms_record" and current is None,
                        "AXIOMS outside its completed declaration phase")
                exact(obj, ["name", "module", "private", "required_public", "kind", "required_type", "axioms"])
                name, owner = obj["name"], obj["module"]
                require((owner, name) == (active_owner, active_name),
                        "AXIOMS record does not match its phase chain")
                require(type(name) is str and name not in seen_names and owner in owners, "Invalid origin/name inventory")
                require(owner == owners[len(origins)], "Origin records out of source order")
                require(type(obj["private"]) is bool and type(obj["required_public"]) is bool and obj["kind"] in KINDS,
                        "Invalid public/private/kind fields")
                require(type(obj["axioms"]) is list and all(type(x) is str and x in ALLOWED for x in obj["axioms"]),
                        "Unexpected recursive axiom")
                require(len(set(obj["axioms"])) == len(obj["axioms"]), "Repeated recursive axiom")
                required = name in expected
                require(obj["required_public"] is required, "Missing or extra required head")
                if required:
                    require((owner, obj["kind"]) == expected[name] and obj["private"] is False,
                            "Required head origin/kind/export mismatch")
                    require(pending is not None and pending.expected_role == "required_type" and
                            pending.owner == owner and pending.declaration == name and
                            same_json(obj["required_type"], pending.root),
                            "Type payload is not bound to this AXIOMS record")
                    n = pending.number
                    out = {"schema": SCHEMA, "tables": pending.raw_tables, "root": pending.root}
                    (a.output / f"payload-{n:02d}.json").write_text(json.dumps(out, ensure_ascii=False, separators=(",", ":")) + "\n")
                    payloads.append(pending.report())
                    pending = None
                    seen_required.add(name)
                else:
                    require(pending is None and obj["required_type"] is None, "Unexpected payload on nonrequired declaration")
                rows.append(obj)
                seen_names.add(name)
                phase_state, active_owner, active_name, active_role = "idle", None, None, None
            elif tag in {"SUPPLEMENTAL_TYPE", "DEFINITION_BODY"}:
                is_type = tag == "SUPPLEMENTAL_TYPE"
                role = "supplemental_type" if is_type else "definition_body"
                binding_state = "supplemental_record" if is_type else "definition_record"
                field = "type" if is_type else "body"
                wanted = supplemental if is_type else bodies
                seen = seen_supplemental if is_type else seen_bodies
                require(phase_state == binding_state and active_role == role and current is None and
                        pending is not None and pending.expected_role == role and len(origins) == 7,
                        "Supplemental binding outside its completed role phase")
                exact(obj, ["name", "module", "kind", "private", "exported", "required_public",
                            "level_parameters", field])
                name, owner = obj["name"], obj["module"]
                require(type(name) is str and name in wanted and name not in seen and
                        (owner, name) == (active_owner, active_name),
                        "Supplemental record identity/uniqueness mismatch")
                require((owner, obj["kind"]) == wanted[name] and obj["private"] is False and
                        obj["exported"] is True and obj["required_public"] is (not is_type),
                        "Supplemental owner/kind/public checks failed")
                original = [r for r in rows if r["name"] == name]
                require(len(original) == 1 and original[0]["module"] == owner and
                        original[0]["kind"] == obj["kind"] and original[0]["private"] is False and
                        original[0]["required_public"] is (not is_type),
                        "Supplemental payload lacks its matching exhaustive AXIOMS record")
                require(pending.owner == owner and pending.declaration == name and same_json(obj[field], pending.root),
                        "Supplemental payload is not bound to its exact output field")
                require(type(obj["level_parameters"]) is list and
                        all(type(x) is str for x in obj["level_parameters"]),
                        "Supplemental universe parameter list is invalid")
                require(all(n.tag != "anonymous" for n in pending.level_params) and
                        obj["level_parameters"] == [name_text(n) for n in pending.level_params],
                        "Supplemental universe parameter order/presentation mismatch")
                n = pending.number
                require(n == (24 if is_type else 25), "Supplemental payload ID is not unique/in order")
                out = {"schema": SCHEMA, "tables": pending.raw_tables, "root": pending.root}
                (a.output / f"payload-{n:02d}.json").write_text(json.dumps(out, ensure_ascii=False, separators=(",", ":")) + "\n")
                payloads.append(pending.report())
                pending = None
                seen.add(name)
                (supplemental_rows if is_type else definition_rows).append(obj)
                phase_state, active_owner, active_name, active_role = "idle", None, None, None
            elif tag == "ORIGIN":
                require(phase_state == "idle" and current is None and pending is None and
                        len(origins) < len(owners), "Incomplete origin")
                exact(obj, ["module", "declarations", "private", "required_public"])
                owner = owners[len(origins)]
                require(obj["module"] == owner, "Origin summary order mismatch")
                own = [r for r in rows if r["module"] == owner]
                require(count(obj["declarations"]) == len(own) > 0 and
                        count(obj["private"]) == sum(r["private"] for r in own) and
                        count(obj["required_public"]) == sum(r["required_public"] for r in own), "Origin counts mismatch")
                origins.append(obj)
            elif tag == "SUMMARY":
                require(phase_state == "idle" and current is None and pending is None and len(origins) == 7 and
                        len(payloads) == 26 and seen_required == set(expected) and
                        seen_supplemental == set(supplemental) and seen_bodies == set(bodies),
                        "Incomplete global seven-origin/24+1+1 inventory")
                require(dict(Counter(r["role"] for r in payloads)) == ROLE_COUNTS,
                        "Completed payload role counts mismatch")
                exact(obj, ["expression_schema", "serialized_required_types", "serialized_supplemental_types",
                            "serialized_definition_bodies", "serialized_payloads", "origins", "declarations",
                            "private", "required_public", "supplemental_types", "definition_bodies", "distinct_axioms"])
                require(obj["expression_schema"] == SCHEMA and count(obj["serialized_required_types"]) == 24 and
                        count(obj["serialized_supplemental_types"]) == count(obj["supplemental_types"]) == 1 and
                        count(obj["serialized_definition_bodies"]) == count(obj["definition_bodies"]) == 1 and
                        count(obj["serialized_payloads"]) == 26 and count(obj["origins"]) == 7 and
                        count(obj["declarations"]) == len(rows) and
                        count(obj["private"]) == sum(r["private"] for r in rows) and count(obj["required_public"]) == 24,
                        "Global summary role/origin counts mismatch")
                ax = set(x for r in rows for x in r["axioms"])
                require(type(obj["distinct_axioms"]) is list and set(obj["distinct_axioms"]) == ax and
                        len(obj["distinct_axioms"]) == len(ax), "Global recursive axioms mismatch")
                summary = obj
            else:
                raise ValueError(f"Unknown audit tag {tag}")
    require(raw_hash.hexdigest() == a.log_sha256, "Full raw log hash mismatch")
    require(summary is not None and current is None and pending is None, "Missing complete terminal summary")
    require(set(phases) == {"inventory", "inventory_complete", "axioms", "kernel_type",
                            "supplemental_type", "definition_body",
                            "metadata_free_check", "dag_encoding", "dag_roundtrip"},
            "Incomplete or unknown phase inventory")
    require(phases["inventory"] == phases["inventory_complete"] == 1 and phases["axioms"] == len(rows) and
            phases["kernel_type"] == 24 and phases["supplemental_type"] == phases["definition_body"] == 1 and
            all(phases[k] == 26 for k in ["metadata_free_check", "dag_encoding", "dag_roundtrip"]),
            "Phase coverage mismatch")
    report = {"schema": "independent-relative-universal-dag-readback-v2",
              "representation_and_accounting_verified": True, "proof_acceptance": False,
              "audit_source_sha256": a.audit_sha256, "complete_log_sha256": a.log_sha256,
              "log_bytes": offset, "physical_lines": count_lines, "phases": dict(phases),
              "origins": origins, "payloads": payloads, "summary": summary,
              "supplemental_types": supplemental_rows, "definition_bodies": definition_rows,
              "payload_role_counts": dict(Counter(r["role"] for r in payloads)),
              "limitation": "Literal representation independently reconstructed. Build provenance, kernel result and original mathematical contract require separate acceptance."}
    (a.output / "readback.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    (a.output / "axioms.json").write_text(json.dumps(rows, indent=2, ensure_ascii=False) + "\n")
    (a.output / "supplemental-types.json").write_text(json.dumps(supplemental_rows, indent=2, ensure_ascii=False) + "\n")
    (a.output / "definition-bodies.json").write_text(json.dumps(definition_rows, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"payloads": len(payloads), "origins": len(origins), "declarations": len(rows),
                      "payload_role_counts": dict(Counter(r["role"] for r in payloads)),
                      "representation_and_accounting_verified": True, "proof_acceptance": False}))

if __name__ == "__main__":
    main()
