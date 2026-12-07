"""Check explicit ConstantInfo kinds and exhaustive originating declarations.

This module is pure: importing it never starts a compiler or touches a workspace.
The caller binds its input bytes to the successful strict audit receipt.
The compiled Lean audit checks exact originating public ConstantInfo kinds,
including the retained chart structure as an inductive with structure metadata.
Every originating record emits its actual kind. This adapter independently checks
the recorded kinds, complete inventory, public visibility, totals and recursive axioms.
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
    totals = []
    for line in text.splitlines():
        record_marker = spec["audit_record_prefix"] + " "
        origin_marker = spec["audit_origin_prefix"] + " "
        total_marker = spec["audit_total_prefix"] + " "
        if record_marker in line:
            row = unique_json(line.split(record_marker, 1)[1])
            require(set(row) == {"name", "module", "kind", "private", "required_public",
                                 "axioms"}, "Unexpected audit record fields")
            require(isinstance(row["kind"], str) and row["kind"] in CONSTANT_KINDS,
                    "Unexpected ConstantInfo kind")
            owner, name = row["module"], row["name"]
            require(owner in expected, "Unexpected implementation origin")
            require(isinstance(name, str) and name and name not in seen,
                    "Empty or duplicate originating declaration")
            seen.add(name)
            require(type(row["private"]) is bool and type(row["required_public"]) is bool,
                    "Audit visibility flags must be booleans")
            require(isinstance(row["axioms"], list) and
                    all(isinstance(a, str) for a in row["axioms"]), "Invalid recursive axiom array")
            require(set(row["axioms"]) <= ALLOWED_AXIOMS, "Unexpected recursive axiom")
            required_kind = expected[owner].get(name)
            require(row["required_public"] == (required_kind is not None), "Required-head inventory differs")
            if required_kind is not None:
                require(not row["private"], "Required head is private")
                require(row["kind"] == required_kind, "Required ConstantInfo kind differs")
            rows[owner].append(row)
        elif origin_marker in line:
            summary = unique_json(line.split(origin_marker, 1)[1])
            owner = summary.get("module")
            require(owner in expected and owner not in summaries,
                    "Unexpected or duplicate implementation summary")
            summaries[owner] = summary
        elif total_marker in line:
            totals.append(unique_json(line.split(total_marker, 1)[1]))
    require(set(summaries) == set(expected), "Missing implementation summary")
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
            "required_public": len(required),
        }
        observed = summaries[owner]
        require(set(observed) == set(wanted), "Unexpected origin-summary fields")
        require(all(type(observed[k]) is int for k in
                    ("declarations", "private", "required_public")), "Summary counts must be integers")
        observed = dict(observed)
        require(observed == wanted, "Per-declaration and origin-summary records disagree")
        output.append(wanted)
    require(len(totals)==1, "Missing or duplicated full audit total")
    wanted_total={
        "origins":len(expected),
        "declarations":sum(len(v) for v in rows.values()),
        "private":sum(row["private"] for declarations in rows.values() for row in declarations),
        "required_public":len(expected_items),
        "distinct_axioms":sorted({axiom for declarations in rows.values() for row in declarations for axiom in row["axioms"]}),
    }
    observed_total=totals[0]
    require(set(observed_total)==set(wanted_total), "Unexpected full audit total fields")
    require(all(type(observed_total[k]) is int for k in wanted_total if k!="distinct_axioms"), "Full audit total counts must be integers")
    require(isinstance(observed_total["distinct_axioms"],list), "Invalid total axiom array")
    observed_total=dict(observed_total)
    observed_total["distinct_axioms"]=sorted(observed_total["distinct_axioms"])
    require(observed_total==wanted_total, "Full audit total disagrees with originating declarations")
    return {
        "schema": "continuation-regularity-actual-origin-audit/v2",
        "origins": output,
        "declarations": sum(len(v) for v in rows.values()),
        "private": sum(row["private"] for declarations in rows.values() for row in declarations),
        "required_public": len(expected_items),
        "required_theorems": sum(kind == "theorem" for _, _, kind in expected_items),
        "required_definitions": sum(kind == "definition" for _, _, kind in expected_items),
        "required_inductives": sum(kind == "inductive" for _, _, kind in expected_items),
        "allowed_recursive_axioms": sorted(ALLOWED_AXIOMS),
    }
