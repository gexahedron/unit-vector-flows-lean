"""Check complete actual-origin declarations, public types and recursive axioms.

This module is pure: importing it never starts a compiler or touches a workspace.
The caller binds its input bytes to the successful strict audit receipt.
The compiled Lean audit checks exact originating public ConstantInfo kinds,
including the four required inductive declaration heads.
Every originating record emits its actual kind. This adapter independently checks
the recorded kinds, complete inventory, public visibility, totals and recursive axioms.
Endpoint-cap records additionally bind exported flags and elaborated public types.
Type fingerprints are consistency checks, not cryptographic type hashes.
"""
import json


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONSTANT_KINDS = {"axiom", "definition", "theorem", "opaque", "quotient",
                  "inductive", "constructor", "recursor"}
REQUIRED_KINDS = {"definition", "theorem", "inductive"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate audit JSON field: " + key)
            result[key] = value
        return result

    def invalid(value):
        raise ValueError("Non-finite audit JSON value: " + value)

    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)


def string_set(value, label):
    require(isinstance(value, list) and all(isinstance(v, str) for v in value),
            "Invalid " + label + " array")
    require(len(value) == len(set(value)), "Duplicate " + label)
    return set(value)


def natural(value, label):
    require(type(value) is int and value >= 0, "Invalid natural number: " + label)


def validate_log(text, spec):
    expected = spec["required_heads"]
    require(isinstance(expected, dict) and expected, "Implementation origins must be pinned")
    expected_items = [(owner, name, kind) for owner, heads in expected.items()
                      for name, kind in heads.items()]
    require(expected_items, "At least one required exported declaration must be pinned")
    require(len({name for _, name, _ in expected_items}) == len(expected_items),
            "Required public heads are duplicated across origins")
    require(all(kind in REQUIRED_KINDS for _, _, kind in expected_items),
            "Unexpected public declaration kind")
    rows = {owner: [] for owner in expected}
    summaries = {}
    seen = set()
    public = {}
    declarations = {}
    totals = []
    for line in text.splitlines():
        record_marker = spec["audit_record_prefix"] + " "
        origin_marker = spec["audit_origin_prefix"] + " "
        total_marker = spec["audit_total_prefix"] + " "
        public_marker = spec["audit_public_prefix"] + " "
        require(sum(marker in line for marker in (record_marker, origin_marker, total_marker, public_marker)) <= 1,
                "Ambiguous audit marker line")
        if record_marker in line:
            row = unique_json(line.split(record_marker, 1)[1])
            require(set(row) == {"name", "module", "kind", "private", "exported", "required_public",
                                 "type_fingerprint", "axioms"}, "Unexpected audit record fields")
            require(isinstance(row["kind"], str) and row["kind"] in CONSTANT_KINDS,
                    "Unexpected ConstantInfo kind")
            owner, name = row["module"], row["name"]
            require(owner in expected, "Unexpected implementation origin")
            require(isinstance(name, str) and name and name not in seen,
                    "Empty or duplicate originating declaration")
            seen.add(name)
            require(all(type(row[k]) is bool for k in ("private", "exported", "required_public")),
                    "Audit visibility flags must be booleans")
            natural(row["type_fingerprint"], "originating type fingerprint")
            require(string_set(row["axioms"], "recursive axiom") <= ALLOWED_AXIOMS,
                    "Unexpected recursive axiom")
            required_kind = expected[owner].get(name)
            require(row["required_public"] == (required_kind is not None), "Required-head inventory differs")
            if required_kind is not None:
                require(not row["private"] and row["exported"], "Required head is not publicly exported")
                require(row["kind"] == required_kind, "Required ConstantInfo kind differs")
            rows[owner].append(row)
            declarations[name] = row
        elif origin_marker in line:
            summary = unique_json(line.split(origin_marker, 1)[1])
            owner = summary.get("module")
            require(owner in expected and owner not in summaries,
                    "Unexpected or duplicate implementation summary")
            summaries[owner] = summary
        elif total_marker in line:
            totals.append(unique_json(line.split(total_marker, 1)[1]))
        elif public_marker in line:
            row = unique_json(line.split(public_marker, 1)[1])
            require(set(row) == {"name", "module", "kind", "level_parameters",
                                 "type_fingerprint", "type"}, "Unexpected public-type fields")
            owner, name = row["module"], row["name"]
            require(owner in expected and isinstance(name, str) and name in expected[owner],
                    "Unexpected public-type declaration")
            require(name not in public and row["kind"] == expected[owner][name],
                    "Duplicate public-type declaration or wrong kind")
            string_set(row["level_parameters"], "type level parameter")
            natural(row["type_fingerprint"], "public type fingerprint")
            require(isinstance(row["type"], str) and row["type"].strip(), "Empty public elaborated type")
            public[name] = row
    require(set(summaries) == set(expected), "Missing implementation summary")
    require(set(public) == {name for _, name, _ in expected_items}, "Missing required public type")
    for name, row in public.items():
        require(name in declarations, "Public type has no originating declaration")
        declaration = declarations[name]
        require(all(row[k] == declaration[k] for k in ("name", "module", "kind", "type_fingerprint")),
                "Public type disagrees with originating declaration")
    output = []
    for owner, required in expected.items():
        declarations = rows[owner]
        require(declarations, "Empty actual-origin declaration inventory")
        require({row["name"] for row in declarations if row["required_public"]} == set(required),
                "Missing required exported declaration")
        axioms = sorted({axiom for row in declarations for axiom in row["axioms"]})
        wanted = {
            "module": owner,
            "declarations": len(declarations),
            "private": sum(row["private"] for row in declarations),
            "exported": sum(row["exported"] for row in declarations),
            "required_public": len(required),
            "required_theorems": sum(kind == "theorem" for kind in required.values()),
            "required_definitions": sum(kind == "definition" for kind in required.values()),
            "required_inductives": sum(kind == "inductive" for kind in required.values()),
            "distinct_axioms": axioms,
        }
        observed = summaries[owner]
        require(set(observed) == set(wanted), "Unexpected origin-summary fields")
        for key in wanted.keys() - {"module", "distinct_axioms"}:
            natural(observed[key], "origin summary " + key)
        string_set(observed["distinct_axioms"], "origin distinct axiom")
        observed = dict(observed, distinct_axioms=sorted(observed["distinct_axioms"]))
        require(observed == wanted, "Per-declaration and origin-summary records disagree")
        output.append(wanted)
    require(len(totals)==1, "Missing or duplicated full audit total")
    wanted_total={
        "modules":len(expected),
        "declarations":sum(len(v) for v in rows.values()),
        "private":sum(row["private"] for declarations in rows.values() for row in declarations),
        "exported":sum(row["exported"] for declarations in rows.values() for row in declarations),
        "required_public":len(expected_items),
        "required_theorems":sum(kind == "theorem" for _, _, kind in expected_items),
        "required_definitions":sum(kind == "definition" for _, _, kind in expected_items),
        "required_inductives":sum(kind == "inductive" for _, _, kind in expected_items),
        "allowed_axioms":sorted(ALLOWED_AXIOMS),
        "distinct_axioms":sorted({axiom for declarations in rows.values() for row in declarations for axiom in row["axioms"]}),
    }
    observed_total=totals[0]
    require(set(observed_total)==set(wanted_total), "Unexpected full audit total fields")
    for key in wanted_total.keys() - {"allowed_axioms", "distinct_axioms"}:
        natural(observed_total[key], "full audit total " + key)
    for key in ("allowed_axioms", "distinct_axioms"):
        string_set(observed_total[key], "total " + key)
    observed_total=dict(observed_total)
    observed_total["distinct_axioms"]=sorted(observed_total["distinct_axioms"])
    observed_total["allowed_axioms"]=sorted(observed_total["allowed_axioms"])
    require(observed_total==wanted_total, "Full audit total disagrees with originating declarations")
    return {
        "schema": "continuation-endpoint-caps-actual-origin-audit/v1",
        "origins": output,
        "declarations": sum(len(v) for v in rows.values()),
        "private": sum(row["private"] for declarations in rows.values() for row in declarations),
        "exported": sum(row["exported"] for declarations in rows.values() for row in declarations),
        "required_public": len(expected_items),
        "required_theorems": sum(kind == "theorem" for _, _, kind in expected_items),
        "required_definitions": sum(kind == "definition" for _, _, kind in expected_items),
        "required_inductives": sum(kind == "inductive" for _, _, kind in expected_items),
        "public_types": [public[name] for name in sorted(public)],
        "allowed_recursive_axioms": sorted(ALLOWED_AXIOMS),
    }
