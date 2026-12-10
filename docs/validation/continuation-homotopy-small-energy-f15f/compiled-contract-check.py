#!/usr/bin/env python3
"""Reproduce the independent inspection of the exact compiled final type.

Input comes from the source-bound exhaustive Audit decoder. This checks the
shared constructor graph and binder shifts; it is not another Lean compiler.
The fixed digest is the development type independently reviewed on 10 Dec 2026.
A final fresh compiler receipt and complete Audit remain separate requirements.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run this evidence check without Python -O")

ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location("homotopy_decoder",
    ROOT / "tools/lean/continuation_homotopy_small_energy_audit_f15f.py")
DECODER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(DECODER)
THEOREM = DECODER.PREFIX + "retained_homotopy_small_energy"
TYPE_SHA256 = "d88aaf0f2c985782746bfbea2ada896e02445855515aa26b1aef77851c1f57f3"


def name_display(name):
    # Display only: exact comparisons below retain Name str/num constructors.
    parts = []
    while name[0] != "anonymous":
        parts.append(str(name[2]))
        name = name[1]
    return ".".join(reversed(parts))


def spine(expression):
    arguments = []
    while expression[0] == "app":
        arguments.append(expression[2])
        expression = expression[1]
    return expression, list(reversed(arguments))


def head(expression):
    function, _ = spine(expression)
    return name_display(function[1]) if function[0] == "const" else function[0]


def reference(expression, context):
    assert expression[0] == "bvar" and expression[1] < len(context)
    return context[-1 - expression[1]]


def same(left, left_context, right, right_context):
    """Strict constructors, allowing only the recorded surrounding binder shift."""
    seen = set()

    def compare(a, ca, b, cb, depth):
        key = (id(a), id(b), depth)
        if key in seen:
            return True
        seen.add(key)
        if a[0] != b[0]:
            return False
        tag = a[0]
        if tag == "bvar":
            return reference(a, ca) == reference(b, cb)
        if tag in ("const", "sort", "litNat", "litStr"):
            return a == b
        if tag == "app":
            return compare(a[1], ca, b[1], cb, depth) and compare(a[2], ca, b[2], cb, depth)
        if tag in ("lam", "forallE"):
            return (a[1] == b[1] and a[4] == b[4] and compare(a[2], ca, b[2], cb, depth)
                and compare(a[3], ca + [("local", depth)], b[3], cb + [("local", depth)], depth + 1))
        if tag == "letE":
            return (a[1] == b[1] and a[5] == b[5] and compare(a[2], ca, b[2], cb, depth)
                and compare(a[3], ca, b[3], cb, depth)
                and compare(a[4], ca + [("local", depth)], b[4], cb + [("local", depth)], depth + 1))
        if tag == "proj":
            return a[1:3] == b[1:3] and compare(a[3], ca, b[3], cb, depth)
        raise ValueError("Unexpected constructor after complete DAG validation: " + tag)

    return compare(left, left_context, right, right_context, 0)


def check(public):
    row = public[THEOREM]
    assert DECODER.sha(row["type"].encode()) == TYPE_SHA256
    expression, universes = DECODER.reconstruct_type(row["type"])
    assert universes == ()
    context, binders, conditions, existentials = [], [], [], []
    while expression[0] == "forallE":
        name = name_display(expression[1])
        binders.append((name, expression[2], context.copy()))
        context.append(name)
        expression = expression[3]
    outer_count = len(binders)
    assert outer_count == 29
    while True:
        if expression[0] == "forallE":
            name = name_display(expression[1])
            key = name if name in ("T", "input", "output", "u", "z", "r") else ("premise", len(binders))
            binders.append((key, expression[2], context.copy()))
            context.append(key)
            expression = expression[3]
            continue
        function, arguments = spine(expression)
        tag = head(function)
        if tag == "Exists":
            predicate = arguments[-1]
            assert predicate[0] == "lam"
            name = name_display(predicate[1])
            existentials.append(name)
            context.append(name)
            expression = predicate[3]
            continue
        if tag == "And":
            conditions.append((arguments[-2], context.copy()))
            expression = arguments[-1]
            continue
        break
    named = {name: (domain, local) for name, domain, local in binders if isinstance(name, str)}
    assert existentials == ["δ", "C"]
    assert head(conditions[0][0]) == "GT.gt"
    assert reference(spine(conditions[0][0])[1][-2], conditions[0][1]) == "δ"
    assert head(conditions[1][0]) == "GE.ge"
    assert reference(spine(conditions[1][0])[1][-2], conditions[1][1]) == "C"
    assert head(named["input"][0]) == head(named["output"][0]) == "JainFirst.Floer.HamiltonianChord"
    assert same(*named["input"], *named["output"])
    chord_arguments = spine(named["input"][0])[1]
    assert head(chord_arguments[-3]) == "JainFirst.Unconditional.CylindricalAlignedMembers.retainedData"
    solution_arguments = spine(named["u"][0])[1]
    solution_context = named["u"][1]
    assert head(named["u"][0]) == "JainFirst.Floer.ContinuationStrip"
    datum = solution_arguments[-5]
    assert head(datum) == "JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData"
    assert [reference(a, solution_context) for a in spine(datum)[1][-4:]] == ["bfirst", "bsecond", "T", "c"]
    assert head(solution_arguments[-4]) == "JainFirst.Pairwise.NativeRelativeContinuationMoving.lowerTrack"
    assert reference(spine(solution_arguments[-4])[1][-1], solution_context) == "T"
    assert solution_arguments[-3][0] == "lam"
    assert same(solution_arguments[-3][3], solution_context + [("upper-time", 0)],
                chord_arguments[-1], named["input"][1])
    for endpoint, argument in zip(["input", "output"], solution_arguments[-2:]):
        assert reference(spine(argument)[1][-1], solution_context) == endpoint
    premises = binders[outer_count:]
    assert len(premises) == 11
    assert [name for name, _, _ in premises if isinstance(name, str)] == ["T", "input", "output", "u", "z", "r"]
    smallness, smallness_context = premises[-1][1:]
    assert head(smallness) == "LT.lt"
    smallness_arguments = spine(smallness)[1]
    mass = smallness_arguments[-2]
    assert reference(smallness_arguments[-1], smallness_context) == "δ" and head(mass) == "HAdd.hAdd"
    assert head(expression) == "LE.le"
    left, right = spine(expression)[1][-2:]
    assert head(right) == "HMul.hMul"
    constant, conclusion_mass = spine(right)[1][-2:]
    assert reference(constant, context) == "C" and same(mass, smallness_context, conclusion_mass, context)
    radius_squared, integral = spine(mass)[1][-2:]
    assert head(integral) == "MeasureTheory.integral"
    measure, integrand = spine(integral)[1][-2:]
    assert integrand[0] == "lam"
    density = integrand[3]
    integral_context = smallness_context + [name_display(integrand[1])]
    assert head(density) == "JainFirst.Floer.continuationDensity"
    density_arguments = spine(density)[1]
    assert same(density_arguments[-3], integral_context, datum, solution_context)
    assert head(density_arguments[-2]) == "JainFirst.Floer.ContinuationStrip.map"
    assert reference(spine(density_arguments[-2])[1][-1], integral_context) == "u"
    assert head(measure) == "MeasureTheory.Measure.restrict"
    region = spine(measure)[1][-1]
    assert head(region) == "Min.min"
    ball, strip = spine(region)[1][-2:]
    assert head(ball) == "Metric.ball" and head(strip) == "JainFirst.Floer.closedStrip"
    assert [reference(a, smallness_context) for a in spine(ball)[1][-2:]] == ["z", "r"]
    assert head(left) == "HMul.hMul"
    left_radius, norm_squared = spine(left)[1][-2:]
    assert same(left_radius, context, radius_squared, smallness_context) and head(norm_squared) == "HPow.hPow"
    norm = spine(norm_squared)[1][-2]
    assert head(norm) == "Norm.norm"
    derivative = spine(norm)[1][-1]
    assert head(derivative) == "fderivWithin"
    function, source, point = spine(derivative)[1][-3:]
    assert head(source) == "JainFirst.Floer.closedStrip" and reference(point, context) == "z"
    assert head(function) == "Function.comp"
    embedding, strip_map = spine(function)[1][-2:]
    assert head(spine(embedding)[1][-1]) == "JainFirst.Pairwise.cobordismFixedBoundary_fullAmbientInclusion"
    assert head(strip_map) == "JainFirst.Floer.stripMap"
    native_map = spine(strip_map)[1][-1]
    assert head(native_map) == "JainFirst.Floer.ContinuationStrip.map"
    assert reference(spine(native_map)[1][-1], context) == "u"
    return {"theorem": THEOREM, "type_sha256": TYPE_SHA256, "outer_binders": outer_count,
        "threshold_and_constant_before_all_necks": True, "complete_original_chord_endpoints": True,
        "original_translated_datum_parameter_order": ["bfirst", "bsecond", "T", "c"],
        "original_native_solution": True, "original_fixed_upper_brane": True,
        "same_original_mass_in_hypothesis_and_conclusion": True,
        "mass_density_datum_structurally_matches_solution_datum": True,
        "local_region": "Metric.ball z r ∩ closedStrip", "original_fixed_ambient_embedding": True,
        "full_fderivWithin_on_closedStrip": True,
        "acceptance": "compiled-type inspection; separate source-bound fresh compiler receipt and exhaustive Audit required"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--types", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    arguments = parser.parse_args()
    result = check(DECODER.decode(arguments.types.read_bytes()))
    DECODER.write_json(arguments.output, result)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
