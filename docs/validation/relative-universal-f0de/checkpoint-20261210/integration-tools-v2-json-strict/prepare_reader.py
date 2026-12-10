#!/usr/bin/env python3
"""Derive a separately scoped V2 reader; do not edit or execute the V1 reader."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import pprint

HERE = Path(__file__).resolve().parent
LANE = HERE.parent
base_bytes = (LANE / "integration-tools/read_dag_evidence.py").read_bytes()
assert hashlib.sha256(base_bytes).hexdigest() == "0714898fd4e3f4bfe18642b818b6f80c1fa68d9f89635df24960842ffe0ee432"
base = base_bytes.decode()
inventory_path = LANE / "fallback-metadata-free-dag-seven-v2/role-inventory.json"
inventory_bytes = inventory_path.read_bytes()
inventory = json.loads(inventory_bytes)
expected = {r["name"]: (r["owner"], r["kind"]) for r in inventory["required_types"]}
supplemental = {r["name"]: (r["owner"], r["kind"]) for r in inventory["supplemental_types"]}
bodies = {r["name"]: (r["owner"], r["kind"]) for r in inventory["definition_bodies"]}
assert len(inventory["owners"]) == 7 and len(expected) == 24 and len(supplemental) == len(bodies) == 1
operations = []
source = base


def replace(old, new, description):
    global source
    assert source.count(old) == 1, (description, source.count(old))
    operations.append({"old": old, "new": new, "description": description})
    source = source.replace(old, new, 1)


replace("The source, original archive, output receipts and mathematical contract require\n",
        "This separate V2 reader requires exactly seven origins and 24+1+1 payloads.\n"
        "It rejects V1 wire schema and does not change the V1 reader's acceptance.\n"
        "The source, original archive, output receipts and mathematical contract require\n",
        "Label the separately scoped V2 reader")
replace('SCHEMA = "relative-universal-kernel-expr-dag-metadata-free-v1"',
        'SCHEMA = "relative-universal-kernel-expr-dag-metadata-free-v2"',
        "Require the explicit V2 wire schema")
constants = "\n".join([
    "EXPECTED_OWNERS = " + pprint.pformat(inventory["owners"], width=110, sort_dicts=False),
    "EXPECTED_REQUIRED = " + pprint.pformat(expected, width=110, sort_dicts=False),
    "EXPECTED_SUPPLEMENTAL = " + pprint.pformat(supplemental, width=110, sort_dicts=False),
    "EXPECTED_DEFINITION_BODIES = " + pprint.pformat(bodies, width=110, sort_dicts=False),
    'ROLE_COUNTS = {"required_type": 24, "supplemental_type": 1, "definition_body": 1}',
    'PAYLOAD_ROLES = ("required_type",) * 24 + ("supplemental_type", "definition_body")',
]) + "\n"
replace("MAX_LINE = 16 * 1024 * 1024\n", "MAX_LINE = 16 * 1024 * 1024\n\n" + constants,
        "Pin the exact seven-owner, 24-head and two supplemental source inventories")
replace("    def __init__(self, number):\n        self.number = number\n",
        "    def __init__(self, number, expected_role):\n        self.number = number\n"
        "        require(expected_role in ROLE_COUNTS, \"Unknown expected payload role\")\n"
        "        self.expected_role = expected_role\n",
        "Bind each payload decoder to its independently expected role")
replace('        require(root["role"] == "required_type" and root["metadata_free"] is True and\n',
        '        require(root["role"] == self.expected_role and root["metadata_free"] is True and\n',
        "Check the parsed root role against the expected source/phase role")
replace('        return {"payload": self.number, "module": self.owner, "name": self.declaration,\n',
        '        return {"payload": self.number, "module": self.owner, "name": self.declaration,\n'
        '                "role": self.expected_role,\n',
        "Report the validated role with each reconstructed payload")
replace('    require(len(owners) == 6 and len(expected) == 20, "Reader is bound to the six-origin/twenty-head source")\n    return owners, expected\n',
        r'''    require(owners == EXPECTED_OWNERS and expected == EXPECTED_REQUIRED,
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
''',
        "Compare all source-derived roles with their exact expected names, owners and kinds")
replace('    owners, expected = source_inventory(source.decode("utf-8"))\n',
        '    owners, expected, supplemental, bodies = source_inventory(source.decode("utf-8"))\n',
        "Load the constructor and body inventories alongside the 24 heads")
replace('    payloads, rows, origins = [], [], []\n',
        '    payloads, rows, origins = [], [], []\n    supplemental_rows, definition_rows = [], []\n'
        '    seen_supplemental, seen_bodies = set(), set()\n',
        "Track mandatory constructor and body records separately")
replace('    phase_state, active_owner, active_name = "before_inventory", None, None\n',
        '    phase_state, active_owner, active_name, active_role = "before_inventory", None, None, None\n',
        "Carry the expected role through the strict phase chain")
old_phase = source[source.index('            if tag == "PHASE":'):source.index('            elif tag == "DAG_NODE":')]
new_phase = '''            if tag == "PHASE":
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
'''
replace(old_phase, new_phase, "Extend the exact PHASE state chain to ordered constructor and body roles")
replace('                if current is None:\n                    current = Payload(len(payloads))\n',
        '                if current is None:\n'
        '                    require(len(payloads) < 26 and active_role == PAYLOAD_ROLES[len(payloads)],\n'
        '                            "Payload role/count order mismatch")\n'
        '                    current = Payload(len(payloads), active_role)\n',
        "Assign unique payload IDs 0..25 and enforce the role sequence before decoding")
replace('                current = None\n                phase_state = "axioms_record"\n',
        '                current = None\n'
        '                phase_state = {"required_type": "axioms_record",\n'
        '                               "supplemental_type": "supplemental_record",\n'
        '                               "definition_body": "definition_record"}[active_role]\n',
        "Require the correct outer binding record after each role's completed root")
replace('                    require(pending is not None and pending.owner == owner and pending.declaration == name and\n',
        '                    require(pending is not None and pending.expected_role == "required_type" and\n'
        '                            pending.owner == owner and pending.declaration == name and\n',
        "Bind required-type roots to exactly the original AXIOMS.required_type field")
replace('                phase_state, active_owner, active_name = "idle", None, None\n',
        '                phase_state, active_owner, active_name, active_role = "idle", None, None, None\n',
        "Clear the role with each completed original declaration")
extra_records = '''            elif tag in {"SUPPLEMENTAL_TYPE", "DEFINITION_BODY"}:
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
                (a.output / f"payload-{n:02d}.json").write_text(json.dumps(out, ensure_ascii=False, separators=(",", ":")) + "\\n")
                payloads.append(pending.report())
                pending = None
                seen.add(name)
                (supplemental_rows if is_type else definition_rows).append(obj)
                phase_state, active_owner, active_name, active_role = "idle", None, None, None
'''
replace('            elif tag == "ORIGIN":\n', extra_records + '            elif tag == "ORIGIN":\n',
        "Validate full constructor/body records against roles, prior axiom inventory and exact root fields")
old_summary = source[source.index('            elif tag == "SUMMARY":'):source.index('            else:\n                raise ValueError(f"Unknown audit tag')]
new_summary = '''            elif tag == "SUMMARY":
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
'''
replace(old_summary, new_summary, "Require the complete 7/24/1/1 summary and all 26 bound payloads")
replace('    require(set(phases) == {"inventory", "inventory_complete", "axioms", "kernel_type",\n'
        '                            "metadata_free_check", "dag_encoding", "dag_roundtrip"},\n'
        '            "Incomplete or unknown phase inventory")\n'
        '    require(phases["inventory"] == phases["inventory_complete"] == 1 and phases["axioms"] == len(rows) and\n'
        '            all(phases[k] == 20 for k in ["kernel_type", "metadata_free_check", "dag_encoding", "dag_roundtrip"]),\n'
        '            "Phase coverage mismatch")\n',
        '    require(set(phases) == {"inventory", "inventory_complete", "axioms", "kernel_type",\n'
        '                            "supplemental_type", "definition_body",\n'
        '                            "metadata_free_check", "dag_encoding", "dag_roundtrip"},\n'
        '            "Incomplete or unknown phase inventory")\n'
        '    require(phases["inventory"] == phases["inventory_complete"] == 1 and phases["axioms"] == len(rows) and\n'
        '            phases["kernel_type"] == 24 and phases["supplemental_type"] == phases["definition_body"] == 1 and\n'
        '            all(phases[k] == 26 for k in ["metadata_free_check", "dag_encoding", "dag_roundtrip"]),\n'
        '            "Phase coverage mismatch")\n',
        "Keep exact phase accounting with 24 required and 26 total completed expression chains")
replace('    report = {"schema": "independent-relative-universal-dag-readback-v1",\n',
        '    report = {"schema": "independent-relative-universal-dag-readback-v2",\n',
        "Version the expanded readback report explicitly")
replace('              "origins": origins, "payloads": payloads, "summary": summary,\n',
        '              "origins": origins, "payloads": payloads, "summary": summary,\n'
        '              "supplemental_types": supplemental_rows, "definition_bodies": definition_rows,\n'
        '              "payload_role_counts": dict(Counter(r["role"] for r in payloads)),\n',
        "Retain validated supplemental records and role accounting in the complete readback")
replace('    print(json.dumps({"payloads": len(payloads), "origins": len(origins), "declarations": len(rows),\n',
        '    (a.output / "supplemental-types.json").write_text(json.dumps(supplemental_rows, indent=2, ensure_ascii=False) + "\\n")\n'
        '    (a.output / "definition-bodies.json").write_text(json.dumps(definition_rows, indent=2, ensure_ascii=False) + "\\n")\n'
        '    print(json.dumps({"payloads": len(payloads), "origins": len(origins), "declarations": len(rows),\n'
        '                      "payload_role_counts": dict(Counter(r["role"] for r in payloads)),\n',
        "Save exact supplemental/body records and print the three role counts")

recovered = source
for operation in reversed(operations):
    assert recovered.count(operation["new"]) == 1, operation["description"]
    recovered = recovered.replace(operation["new"], operation["old"], 1)
assert recovered.encode() == base_bytes
ast.parse(source)
codec_start = base.index("    def ref(self, table, index):")
codec_end = base.index("    def finish(self, root):")
literal_codec = base[codec_start:codec_end]
assert literal_codec in source
json_helpers = base[base.index("def require(ok, message):"):base.index("class Payload:")]
assert json_helpers in source


def write(name, data):
    if isinstance(data, str):
        data = data.encode()
    path = HERE / name
    if path.exists():
        assert path.read_bytes() == data, f"Refusing nonidentical overwrite of {name}"
    else:
        path.write_bytes(data)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


write("read_dag_evidence_v2.py", source)
write("base-read_dag_evidence_v1.py", base_bytes)
write("inverse-operations.json", json.dumps(operations, ensure_ascii=False, indent=2) + "\n")
write("source-delta.patch", "".join(difflib.unified_diff(
    base.splitlines(keepends=True), source.splitlines(keepends=True),
    fromfile="pinned-v1/read_dag_evidence.py", tofile="inactive-v2/read_dag_evidence_v2.py")))
proof = {"schema": "relative-universal-seven-dag-reader-source-proof-v2",
         "status": "inactive reader source; no actual audit output accepted",
         "proof_acceptance": False,
         "base_sha256": sha(base_bytes), "base_bytes": len(base_bytes),
         "candidate_sha256": sha(source.encode()), "candidate_bytes": len(source.encode()),
         "candidate_git_blob_sha": blob(source.encode()), "inverse_operation_count": len(operations),
         "inverse_exact": True, "python_syntax_parse": True,
         "literal_ref_decode_add_block_exact": True, "literal_ref_decode_add_sha256": sha(literal_codec.encode()),
         "json_nat_count_name_helpers_exact": True, "json_nat_count_name_helpers_sha256": sha(json_helpers.encode()),
         "role_inventory_sha256": sha(inventory_bytes),
         "expected_counts": {"origins": 7, "required_types": 24, "supplemental_types": 1,
                             "definition_bodies": 1, "completed_payloads": 26},
         "v1_reader_unchanged": True,
         "universe_presentation_boundary": "Supplemental level_parameters are compared to the decoded ordered Name values using the existing strict ASCII string-component name_text function; unsupported display names fail explicitly without altering literal DAG reconstruction.",
         "pending": ["Independent source review", "Focused state/role rejection checks", "Complete authenticated actual V2 output readback"]}
write("source-proof.json", json.dumps(proof, ensure_ascii=False, indent=2) + "\n")
print(json.dumps(proof, indent=2))
