"""Validate the immutable four-origin paper disc pregluing Lean audit format.

This module is pure. Its caller binds the exact input log to a successful strict
receipt and pins the audit source bytes. Every declaration row includes its
actual kind; each implementation origin has its own count summary, followed by
one aggregate summary. Private and generated declarations participate equally.
"""
import json

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLARATION_KINDS = {"axiom", "definition", "theorem", "opaque", "quotient",
                     "inductive", "constructor", "recursor"}
REQUIRED_KINDS = {"definition", "theorem"}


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


def exact_fields(value, fields, message):
    require(isinstance(value, dict) and set(value) == set(fields), message)


def integer_counts(value, fields):
    require(all(type(value[key]) is int for key in fields), "Summary counts must be integers")


def validate_log(text, spec):
    expected = spec["required_heads"]
    require(isinstance(expected, dict) and len(expected) == 4,
            "The pinned audit must have exactly four implementation origins")
    required_owners = {}
    for owner, required in expected.items():
        require(isinstance(owner, str) and owner and isinstance(required, dict) and required,
                "Implementation origins and exported heads must be pinned")
        for name, kind in required.items():
            require(isinstance(name, str) and name and name not in required_owners
                    and kind in REQUIRED_KINDS, "Invalid or repeated required public declaration")
            required_owners[name] = owner
    require(len(required_owners) == 62, "The pinned audit must require exactly 62 public heads")
    markers = {
        "record": spec["audit_record_prefix"] + " ",
        "origin": spec["audit_origin_prefix"] + " ",
        "summary": spec["audit_summary_prefix"] + " ",
    }
    require(len(set(markers.values())) == 3, "Audit markers must differ")
    rows, seen, origin_summaries, summaries = [], set(), {}, []
    for line in text.splitlines():
        matches = [(kind, marker) for kind, marker in markers.items() if marker in line]
        if not matches:
            continue
        require(len(matches) == 1, "Ambiguous audit marker")
        tag, marker = matches[0]
        require(line.count(marker) == 1, "Repeated audit marker")
        value = unique_json(line.split(marker, 1)[1])
        if tag == "record":
            exact_fields(value, {"name", "module", "private", "required_public", "kind", "axioms"},
                         "Unexpected audit declaration fields")
            owner, name = value["module"], value["name"]
            require(isinstance(owner, str) and owner in expected, "Unexpected implementation origin")
            require(isinstance(name, str) and name and name not in seen,
                    "Empty or duplicate originating declaration")
            seen.add(name)
            require(type(value["private"]) is bool and type(value["required_public"]) is bool,
                    "Audit visibility flags must be booleans")
            require(isinstance(value["kind"], str) and value["kind"] in DECLARATION_KINDS,
                    "Unknown declaration kind")
            axiom_array(value["axioms"], "Invalid recursive axiom array")
            require(value["required_public"] == (name in expected[owner]),
                    "Required-head inventory differs")
            if name in required_owners:
                require(required_owners[name] == owner, "Required head has the wrong actual owner")
                require(not value["private"] and value["required_public"], "Required head is hidden")
                require(value["kind"] == expected[owner][name], "Required declaration kind differs")
            rows.append(value)
        elif tag == "origin":
            exact_fields(value, {"module", "declarations", "private", "required_public"},
                         "Unexpected origin summary fields")
            owner = value["module"]
            require(isinstance(owner, str) and owner in expected and owner not in origin_summaries,
                    "Unexpected or duplicated implementation origin summary")
            integer_counts(value, {"declarations", "private", "required_public"})
            origin_summaries[owner] = value
        else:
            summaries.append(value)
    require(rows, "Empty actual-origin declaration inventory")
    require({row["name"] for row in rows if row["required_public"]} == set(required_owners),
            "Missing required exported declaration")
    require(set(origin_summaries) == set(expected), "Missing implementation origin summary")
    origin_results = []
    for owner, required in expected.items():
        originating = [row for row in rows if row["module"] == owner]
        require(originating, "Empty implementation origin")
        wanted = {"module": owner, "declarations": len(originating),
                  "private": sum(row["private"] for row in originating),
                  "required_public": len(required)}
        require(origin_summaries[owner] == wanted, "Per-origin counts disagree with declaration rows")
        origin_results.append({**wanted,
            "required_definitions": sum(kind == "definition" for kind in required.values()),
            "required_theorems": sum(kind == "theorem" for kind in required.values()),
            "required_inductives": sum(kind == "inductive" for kind in required.values())})
    require(len(summaries) == 1, "Missing or duplicated exhaustive audit summary")
    wanted = {"origins": len(expected), "declarations": len(rows),
              "private": sum(row["private"] for row in rows),
              "required_public": len(required_owners),
              "distinct_axioms": sorted({axiom for row in rows for axiom in row["axioms"]})}
    observed = summaries[0]
    exact_fields(observed, wanted, "Unexpected exhaustive audit summary fields")
    integer_counts(observed, set(wanted) - {"distinct_axioms"})
    observed = dict(observed)
    observed["distinct_axioms"] = axiom_array(observed["distinct_axioms"],
                                               "Invalid summary axiom array")
    require(observed == wanted, "Per-declaration and exhaustive summary records disagree")
    return {
        "schema": "native-disc-face-preglue-04dd-disc-paper-actual-origin-audit/v1",
        "origins": origin_results,
        **{key: value for key, value in wanted.items() if key != "origins"},
        "required_theorems": sum(row["required_theorems"] for row in origin_results),
        "required_definitions": sum(row["required_definitions"] for row in origin_results),
        "required_inductives": sum(row["required_inductives"] for row in origin_results),
        "kind_validation": "Exact pinned Lean audit checks actual owner, export visibility and ConstantInfo kind; every declaration row reports its actual kind, including OrdinaryFaceFibre and TrineFaceFibre as defnInfo",
        "allowed_recursive_axioms": sorted(ALLOWED_AXIOMS),
    }
