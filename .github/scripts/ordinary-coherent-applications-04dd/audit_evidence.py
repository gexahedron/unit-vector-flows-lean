"""Validate the two immutable single-origin Lean audit log formats.

This module is pure. Its caller binds the exact input log to a successful strict
receipt and pins the audit source bytes. Declaration kinds are checked by those
Lean audits themselves; their per-declaration JSON does not contain a kind field.
"""
import json

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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


def axiom_array(value, message):
    require(isinstance(value, list) and all(isinstance(a, str) for a in value), message)
    require(len(value) == len(set(value)), "Duplicate recursive axiom")
    require(set(value) <= ALLOWED_AXIOMS, "Unexpected recursive axiom")
    return sorted(value)


def validate_log(text, spec):
    expected = spec["required_heads"]
    require(isinstance(expected, dict) and len(expected) == 1,
            "Each pinned audit must have exactly one implementation origin")
    owner, required = next(iter(expected.items()))
    require(isinstance(owner, str) and owner and isinstance(required, dict) and required,
            "Implementation origin and exported heads must be pinned")
    require(all(isinstance(name, str) and name and kind in {"definition", "theorem"}
                for name, kind in required.items()), "Invalid required public declaration inventory")
    require(type(spec["summary_kind_counts"]) is bool, "Summary format must be pinned")
    record_marker = spec["audit_record_prefix"] + " "
    summary_marker = spec["audit_summary_prefix"] + " "
    require(record_marker != summary_marker, "Audit markers must differ")
    rows, seen, summaries = [], set(), []
    for line in text.splitlines():
        if record_marker in line:
            require(summary_marker not in line and line.count(record_marker) == 1,
                    "Ambiguous audit record marker")
            row = unique_json(line.split(record_marker, 1)[1])
            require(isinstance(row, dict) and set(row) ==
                    {"name", "module", "private", "required_public", "axioms"},
                    "Unexpected audit record fields")
            name = row["name"]
            require(row["module"] == owner, "Unexpected implementation origin")
            require(isinstance(name, str) and name and name not in seen,
                    "Empty or duplicate originating declaration")
            seen.add(name)
            require(type(row["private"]) is bool and type(row["required_public"]) is bool,
                    "Audit visibility flags must be booleans")
            axiom_array(row["axioms"], "Invalid recursive axiom array")
            require(row["required_public"] == (name in required),
                    "Required-head inventory differs")
            require(name not in required or not row["private"], "Required head is private")
            rows.append(row)
        elif summary_marker in line:
            require(line.count(summary_marker) == 1, "Ambiguous audit summary marker")
            summaries.append(unique_json(line.split(summary_marker, 1)[1]))
    require(rows, "Empty actual-origin declaration inventory")
    require({row["name"] for row in rows if row["required_public"]} == set(required),
            "Missing required exported declaration")
    require(len(summaries) == 1, "Missing or duplicated exhaustive audit summary")
    axioms = sorted({axiom for row in rows for axiom in row["axioms"]})
    wanted = {
        "origins": 1,
        "declarations": len(rows),
        "private": sum(row["private"] for row in rows),
        "required_public": len(required),
        "distinct_axioms": axioms,
    }
    theorem_count = sum(kind == "theorem" for kind in required.values())
    definition_count = sum(kind == "definition" for kind in required.values())
    if spec["summary_kind_counts"]:
        wanted.update(required_definitions=definition_count, required_theorems=theorem_count)
    else:
        require(definition_count == 0, "Recovery audit must require theorem heads only")
    observed = summaries[0]
    require(isinstance(observed, dict) and set(observed) == set(wanted),
            "Unexpected exhaustive audit summary fields")
    require(all(type(observed[k]) is int for k in wanted if k != "distinct_axioms"),
            "Summary counts must be integers")
    observed = dict(observed)
    observed["distinct_axioms"] = axiom_array(observed["distinct_axioms"],
                                               "Invalid summary axiom array")
    require(observed == wanted, "Per-declaration and exhaustive summary records disagree")
    return {
        "schema": "ordinary-coherent-applications-04dd-actual-origin-audit/v1",
        "origins": [{"module": owner, **{k: v for k, v in wanted.items() if k != "origins"},
                     "required_theorems": theorem_count, "required_definitions": definition_count}],
        "declarations": len(rows),
        "private": wanted["private"],
        "required_public": len(required),
        "required_theorems": theorem_count,
        "required_definitions": definition_count,
        "kind_validation": "Exact pinned Lean audit checks exported ownership and defnInfo/thmInfo; log rows do not claim a kind field",
        "allowed_recursive_axioms": sorted(ALLOWED_AXIOMS),
    }
