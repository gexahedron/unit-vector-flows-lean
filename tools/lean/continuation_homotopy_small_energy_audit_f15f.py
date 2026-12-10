#!/usr/bin/env python3
"""Check this contribution's complete Audit transcript and recover full type DAGs.

This scanner never compiles Lean, changes blueprint status, or supplies missing
proof evidence. The standard fresh controller receipt and independent original
contract review remain necessary. The Name/Level/Expr decoder and adversarial
DAG fixtures are adapted from disc_physical_equation_verify_1da18.py. Every
constructor is retained; shared nodes are never expanded into an enormous tree.
The reviewed Lean producer parses its actual emitted JSON, reconstructs the exact
closed Expr and universe names, and requires byte-identical canonical re-encoding.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

ACTION = "continuation-homotopies--parameter-small-energy"
PREFIX = "JainFirst.Unconditional.ContinuationHomotopySmallEnergy."
MARKER = "CONTINUATION_HOMOTOPY_SMALL_ENERGY_"
DAG_SCHEMA = "continuation-homotopy-small-energy-expr-dag-f15f/v1"
STD3 = {"propext", "Classical.choice", "Quot.sound"}
KINDS = {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
MAX_JSON = 64 * 1024**2
MAX_LOG = 64 * 1024**2
MAX_TYPE_BYTES = 4 * 1024**2
MAX_DAG_NODES = 200000

OWNERS = {
    PREFIX + 'CompactFamilyStructure',
    PREFIX + 'CompactFamilyGradient',
    PREFIX + 'UniformTame',
    PREFIX + 'PhysicalFamily',
    PREFIX + 'GaugeFamily',
    PREFIX + 'RawGraph',
    PREFIX + 'FamilyEnergyReference',
    PREFIX + 'FamilyEnergy',
    PREFIX + 'FamilyReadback',
    PREFIX + 'FamilyCentral',
    PREFIX + 'TranslatedParameters',
    PREFIX + 'TranslatedSmoothFamily',
    PREFIX + 'TranslatedWindows',
    PREFIX + 'TranslatedReading',
    PREFIX + 'TranslatedMeasure',
    PREFIX + 'TranslatedTracks',
    PREFIX + 'TranslatedSourceReading',
    PREFIX + 'TranslatedFamilyApplication',
    PREFIX + 'TranslatedActualReadings',
    PREFIX + 'TranslatedGradient',
    PREFIX + 'SelectedGradient',
}
HEADS = {
    PREFIX + 'frozenFamilyStructure': (PREFIX + 'CompactFamilyStructure', 'definition'),
    PREFIX + 'frozenFamilyStructure_apply': (PREFIX + 'CompactFamilyStructure', 'theorem'),
    PREFIX + 'frozenFamilyLift': (PREFIX + 'CompactFamilyStructure', 'definition'),
    PREFIX + 'frozenFamilyLift_smooth_on': (PREFIX + 'CompactFamilyStructure', 'theorem'),
    PREFIX + 'frozenFamilyLift_mfderiv': (PREFIX + 'CompactFamilyStructure', 'theorem'),
    PREFIX + 'frozenFamilyLift_holomorphic': (PREFIX + 'CompactFamilyStructure', 'theorem'),
    PREFIX + 'frozenFamilyLift_density': (PREFIX + 'CompactFamilyStructure', 'theorem'),
    PREFIX + 'frozenFamilyStructure_tame_at': (PREFIX + 'CompactFamilyStructure', 'theorem'),
    PREFIX + 'exists_confined_locally_tame_gradient': (PREFIX + 'CompactFamilyGradient', 'theorem'),
    PREFIX + 'exists_compact_family_holomorphic_gradient': (PREFIX + 'CompactFamilyGradient', 'theorem'),
    PREFIX + 'frozenFamilyStructure_tame_iff': (PREFIX + 'UniformTame', 'theorem'),
    PREFIX + 'exists_uniform_graph_taming': (PREFIX + 'UniformTame', 'theorem'),
    PREFIX + 'physicalFamily_vectorField_smooth': (PREFIX + 'PhysicalFamily', 'theorem'),
    PREFIX + 'physicalFamily_jointSmooth': (PREFIX + 'PhysicalFamily', 'theorem'),
    PREFIX + 'physicalGraphFamily': (PREFIX + 'PhysicalFamily', 'definition'),
    PREFIX + 'physicalGraphFamily_apply': (PREFIX + 'PhysicalFamily', 'theorem'),
    PREFIX + 'parameterClock_smooth': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'parameterFibreMap_smooth': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'parameterGauge': (PREFIX + 'GaugeFamily', 'definition'),
    PREFIX + 'parameterGauge_jointSmooth': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'parameterGauge_inverse_jointSmooth': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'parameterGauge_mfderiv_first': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'parameterGauge_mfderiv_vertical': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'parameterGaugedStructure': (PREFIX + 'GaugeFamily', 'definition'),
    PREFIX + 'parameterGaugedStructure_jointSmooth': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'parameterGaugedStructure_horizontal': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'parameterGaugedStructure_vertical_tame': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'gaugedGraphFamily': (PREFIX + 'GaugeFamily', 'definition'),
    PREFIX + 'gaugedGraphFamily_apply': (PREFIX + 'GaugeFamily', 'theorem'),
    PREFIX + 'raw_physical_graph_equation': (PREFIX + 'RawGraph', 'theorem'),
    PREFIX + 'parameterStraightenedGraph': (PREFIX + 'RawGraph', 'definition'),
    PREFIX + 'parameterStraightenedGraph_read': (PREFIX + 'RawGraph', 'theorem'),
    PREFIX + 'parameterStraightenedGraph_smooth': (PREFIX + 'RawGraph', 'theorem'),
    PREFIX + 'parameterStraightenedGraph_recover': (PREFIX + 'RawGraph', 'theorem'),
    PREFIX + 'parameterStraightenedGraph_equation': (PREFIX + 'RawGraph', 'theorem'),
    PREFIX + 'parameterStraightenedGraph_lower': (PREFIX + 'RawGraph', 'theorem'),
    PREFIX + 'parameterStraightenedGraph_upper': (PREFIX + 'RawGraph', 'theorem'),
    PREFIX + 'referenceSmoothFamily': (PREFIX + 'FamilyEnergyReference', 'definition'),
    PREFIX + 'referencePhysicalGraphFamily_apply': (PREFIX + 'FamilyEnergyReference', 'theorem'),
    PREFIX + 'referenceFrozenFamily_tame': (PREFIX + 'FamilyEnergyReference', 'theorem'),
    PREFIX + 'referenceFrozenFamily_pairing': (PREFIX + 'FamilyEnergyReference', 'theorem'),
    PREFIX + 'exists_uniform_family_quadratic_bound': (PREFIX + 'FamilyEnergyReference', 'theorem'),
    PREFIX + 'continuationRawDensity_eq_tame_pairing': (PREFIX + 'FamilyEnergy', 'theorem'),
    PREFIX + 'continuationRawDensity_nonneg': (PREFIX + 'FamilyEnergy', 'theorem'),
    PREFIX + 'parameterInverseReadout': (PREFIX + 'FamilyEnergy', 'definition'),
    PREFIX + 'parameterInverseReadout_smooth': (PREFIX + 'FamilyEnergy', 'theorem'),
    PREFIX + 'parameterInverseReadout_mfderiv_vertical': (PREFIX + 'FamilyEnergy', 'theorem'),
    PREFIX + 'exists_uniform_family_graph_pairing': (PREFIX + 'FamilyEnergy', 'theorem'),
    PREFIX + 'exists_uniform_family_graph_density_le': (PREFIX + 'FamilyEnergy', 'theorem'),
    PREFIX + 'parameterGraphCarrier': (PREFIX + 'FamilyReadback', 'definition'),
    PREFIX + 'parameterGraphCarrier_isCompact': (PREFIX + 'FamilyReadback', 'theorem'),
    PREFIX + 'parameterStraightenedGraph_mem_carrier': (PREFIX + 'FamilyReadback', 'theorem'),
    PREFIX + 'parameterAmbientReadback': (PREFIX + 'FamilyReadback', 'definition'),
    PREFIX + 'parameterAmbientReadback_smooth': (PREFIX + 'FamilyReadback', 'theorem'),
    PREFIX + 'parameterAmbientReadback_recover': (PREFIX + 'FamilyReadback', 'theorem'),
    PREFIX + 'exists_uniform_parameter_readback': (PREFIX + 'FamilyReadback', 'theorem'),
    PREFIX + 'exists_uniform_family_central_gradient': (PREFIX + 'FamilyCentral', 'theorem'),
    PREFIX + 'affineParameter': (PREFIX + 'TranslatedParameters', 'definition'),
    PREFIX + 'contDiff_affineParameter': (PREFIX + 'TranslatedParameters', 'theorem'),
    PREFIX + 'isCompact_affineParameter_segment': (PREFIX + 'TranslatedParameters', 'theorem'),
    PREFIX + 'relativeScale_mem_parameterInterval': (PREFIX + 'TranslatedParameters', 'theorem'),
    PREFIX + 'shiftedParameter_mem_compact_segment': (PREFIX + 'TranslatedParameters', 'theorem'),
    PREFIX + 'affineMember': (PREFIX + 'TranslatedParameters', 'definition'),
    PREFIX + 'affineMember_sameComplexStructure': (PREFIX + 'TranslatedParameters', 'theorem'),
    PREFIX + 'affineMember_jointSmooth_hamiltonian': (PREFIX + 'TranslatedParameters', 'theorem'),
    PREFIX + 'translatedData_left_affineMember': (PREFIX + 'TranslatedParameters', 'theorem'),
    PREFIX + 'translatedData_right_affineMember': (PREFIX + 'TranslatedParameters', 'theorem'),
    PREFIX + 'affineSmoothFamily': (PREFIX + 'TranslatedSmoothFamily', 'definition'),
    PREFIX + 'affineSmoothFamily_data': (PREFIX + 'TranslatedSmoothFamily', 'theorem'),
    PREFIX + 'translatedData_fixedDirection_jointSmooth': (PREFIX + 'TranslatedSmoothFamily', 'theorem'),
    PREFIX + 'translatedMovingSmoothFamily': (PREFIX + 'TranslatedSmoothFamily', 'definition'),
    PREFIX + 'translatedMovingSmoothFamily_data': (PREFIX + 'TranslatedSmoothFamily', 'theorem'),
    PREFIX + 'sourceShiftSmoothFamily': (PREFIX + 'TranslatedSmoothFamily', 'definition'),
    PREFIX + 'sourceShiftSmoothFamily_agrees': (PREFIX + 'TranslatedSmoothFamily', 'theorem'),
    PREFIX + 'long_neck_left_ball': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'long_neck_right_ball': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'long_neck_local_window': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'short_neck_negative_ball': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'short_neck_positive_ball': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'short_neck_central_ball': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'translatedData_long_neck_ball': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'translatedData_short_neck_tails': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'translatedTrack_left_ball': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'translatedTrack_right_ball': (PREFIX + 'TranslatedWindows', 'theorem'),
    PREFIX + 'shifted_continuation_timeDerivative_of_agrees': (PREFIX + 'TranslatedReading', 'theorem'),
    PREFIX + 'shifted_continuation_equation_of_agrees': (PREFIX + 'TranslatedReading', 'theorem'),
    PREFIX + 'shifted_continuation_density_of_agrees': (PREFIX + 'TranslatedReading', 'theorem'),
    PREFIX + 'continuationRawDensity_native': (PREFIX + 'TranslatedReading', 'theorem'),
    PREFIX + 'shifted_continuation_density_integrable_of_agrees': (PREFIX + 'TranslatedReading', 'theorem'),
    PREFIX + 'shifted_continuation_lower_of_agrees': (PREFIX + 'TranslatedReading', 'theorem'),
    PREFIX + 'shifted_continuation_upper_of_agrees': (PREFIX + 'TranslatedReading', 'theorem'),
    PREFIX + 'sourceShift_relativeBall_image': (PREFIX + 'TranslatedMeasure', 'theorem'),
    PREFIX + 'shifted_continuation_integral_of_agrees': (PREFIX + 'TranslatedMeasure', 'theorem'),
    PREFIX + 'shifted_continuation_local_mass_of_agrees': (PREFIX + 'TranslatedMeasure', 'theorem'),
    PREFIX + 'shifted_continuation_ambient_derivative': (PREFIX + 'TranslatedMeasure', 'theorem'),
    PREFIX + 'short_neck_two_patch_cover': (PREFIX + 'TranslatedMeasure', 'theorem'),
    PREFIX + 'translatedClockExtended': (PREFIX + 'TranslatedTracks', 'definition'),
    PREFIX + 'translatedClockExtended_smooth': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'translatedClockExtended_lower': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'translatedClockExtended_upper': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'affineClockExtended': (PREFIX + 'TranslatedTracks', 'definition'),
    PREFIX + 'affineClockExtended_smooth': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'affineClockExtended_lower': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'affineClockExtended_upper': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'planarGaugeMotion_lower_image': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'translatedData_left_source_reading': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'translatedData_right_source_reading': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'translatedTrack_gauge_image': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'affineTrack_gauge_image': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'translatedTrack_negative_tail': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'translatedTrack_positive_tail': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'translatedTrack_short_neck_tails': (PREFIX + 'TranslatedTracks', 'theorem'),
    PREFIX + 'SourceReading': (PREFIX + 'TranslatedSourceReading', 'inductive'),
    PREFIX + 'SourceReading.mk': (PREFIX + 'TranslatedSourceReading', 'constructor'),
    PREFIX + 'sourceShift_mem_ball': (PREFIX + 'TranslatedSourceReading', 'theorem'),
    PREFIX + 'SourceReading.closedStrip': (PREFIX + 'TranslatedSourceReading', 'theorem'),
    PREFIX + 'SourceReading.refl': (PREFIX + 'TranslatedSourceReading', 'theorem'),
    PREFIX + 'SourceReading.trans': (PREFIX + 'TranslatedSourceReading', 'theorem'),
    PREFIX + 'sourceShiftSmoothFamily_reading': (PREFIX + 'TranslatedSourceReading', 'theorem'),
    PREFIX + 'exists_collar_source_reading': (PREFIX + 'TranslatedSourceReading', 'theorem'),
    PREFIX + 'exists_uniform_native_reading_gradient': (PREFIX + 'TranslatedFamilyApplication', 'theorem'),
    PREFIX + 'affineLowerLabel': (PREFIX + 'TranslatedActualReadings', 'definition'),
    PREFIX + 'roundTripLowerLabel': (PREFIX + 'TranslatedActualReadings', 'definition'),
    PREFIX + 'affineLowerLabel_negative': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'affineLowerLabel_positive': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'roundTripLowerLabel_negative': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'roundTripLowerLabel_positive': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'original_left_source_reading': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'original_right_source_reading': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'affine_member_central_reading': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'original_long_neck_central_reading': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'original_short_neck_collar_reading': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'original_short_neck_central_reading': (PREFIX + 'TranslatedActualReadings', 'theorem'),
    PREFIX + 'exists_original_translated_gradient': (PREFIX + 'TranslatedGradient', 'theorem'),
    PREFIX + 'retained_homotopy_small_energy': (PREFIX + 'SelectedGradient', 'theorem'),
}

def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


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


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n")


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



def check_source_scope(source):
    require(len(OWNERS) == 21 and len(HEADS) == 135, "Verifier inventory changed")
    direct = set(re.findall(r"^public import (\S+)$", source, re.M))
    private = set(re.findall(r"^import all (\S+)$", source, re.M))
    require(direct == OWNERS and private == OWNERS, "Exact direct public/import-all inventory differs")
    start = source.index("  let scopes : Array (Name × Array (Name × String)) := #[")
    end = source.index("  unless scopes.size == 21 do", start)
    groups = re.findall(r"\(`(JainFirst\.Unconditional\.ContinuationHomotopySmallEnergy\.\w+), #\[(.*?)\]\)",
                        source[start:end], re.S)
    actual = {}
    for owner, body in groups:
        for name, kind in re.findall(r'\(`([^, ]+), "([^"]+)"\)', body):
            require(name not in actual, "Duplicate source public head")
            actual[name] = (owner, kind)
    require(len(groups) == 21 and {o for o, _ in groups} == OWNERS and actual == HEADS,
            "Reviewed required public-head/origin/kind inventory differs")
    for token in (
        "fullEnv.constants.fold", "fullEnv.getModuleIdxFor? name", "env.setExporting false",
        "env.setExporting true", "info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars",
        "let axioms ← collectAxioms name", "unless checkedPublic.size == 135 do",
        "#[`propext, `Classical.choice, `Quot.sound]", "ExprStructMap", "Json.parse serialized",
        "Expr.equal decoded expression", "decodedParameters == parameters",
        "reencoded.compress == serialized", '("type_roundtrip", toJson true)',
        '("type_reencoding", toJson true)', DAG_SCHEMA,
    ):
        require(token in source, "Reviewed audit completeness mechanism missing: " + token)


def read_rows(data):
    require(len(data) <= MAX_LOG, "Oversize Audit log")
    rows = {kind: [] for kind in ("PUBLIC", "AXIOMS", "ORIGIN", "SUMMARY")}
    for number, line in enumerate(data.decode("utf-8").splitlines(), 1):
        # Accept the actual native --json frontend format as well as Lake's
        # rendered diagnostic data, without treating either as build success.
        if line.startswith("{"):
            outer = decode(line.encode())
            if isinstance(outer, dict) and isinstance(outer.get("data"), str):
                line = outer["data"]
        position = line.find(MARKER)
        if position < 0:
            continue
        label, separator, body = line[position + len(MARKER):].partition(" ")
        require(separator and label in rows, f"Malformed Audit marker at line {number}")
        row = decode(body.encode())
        require(isinstance(row, dict), f"Non-object Audit row at line {number}")
        rows[label].append(row)
    return rows


def indexed(rows, field, label):
    result = {}
    for row in rows:
        name = row.get(field)
        require(isinstance(name, str) and name and name not in result, "Duplicate/invalid " + label)
        result[name] = row
    return result


def axiom_set(value, name):
    require(isinstance(value, list) and all(isinstance(a, str) for a in value)
            and len(value) == len(set(value)) and set(value) <= STD3,
            "Unexpected/duplicate recursive axiom in " + name)
    return set(value)


def verify_rows(rows):
    public = indexed(rows["PUBLIC"], "name", "public head")
    declarations = indexed(rows["AXIOMS"], "name", "actual-origin declaration")
    origins = indexed(rows["ORIGIN"], "module", "origin")
    require(set(public) == set(HEADS) and set(origins) == OWNERS and len(rows["SUMMARY"]) == 1,
            "Incomplete/foreign 135-public-head/21-origin transcript")
    require(declarations, "No actual-origin declarations")
    observed = set()
    for name, row in declarations.items():
        require(set(row) == {"name", "module", "private", "required_public", "kind", "axioms"},
                "Actual-origin row schema differs: " + name)
        require(row["module"] in OWNERS and row["kind"] in KINDS,
                "Foreign origin/new axiom/unknown declaration kind: " + name)
        require(type(row["private"]) is bool and type(row["required_public"]) is bool,
                "Invalid declaration Boolean flag: " + name)
        require(row["private"] == name.startswith("_private."), "Private-name flag mismatch: " + name)
        require(row["required_public"] == (name in HEADS), "Required-public flag mismatch: " + name)
        observed |= axiom_set(row["axioms"], name)
    structures = {}
    for name, row in public.items():
        require(set(row) == {"name", "module", "kind", "level_parameters", "type_fingerprint",
                            "type_encoding", "type_roundtrip", "type_reencoding", "type"},
                "Complete DAG public-row schema differs: " + name)
        owner, kind = HEADS[name]
        require((row["module"], row["kind"]) == (owner, kind)
                and name in declarations and declarations[name]["module"] == owner
                and declarations[name]["kind"] == kind and declarations[name]["private"] is False,
                "Public head actual origin/kind/export status differs: " + name)
        require(integer(row["type_fingerprint"], "type fingerprint") < 2**64,
                "Oversize type fingerprint")
        require(row["type_encoding"] == DAG_SCHEMA and row["type_roundtrip"] is True
                and row["type_reencoding"] is True,
                "Missing exact serialized round-trip/re-encoding check: " + name)
        structures[name] = verify_type_dag(row["type"], row["level_parameters"])
    for owner, row in origins.items():
        require(set(row) == {"module", "declarations", "private", "required_public"},
                "Origin summary schema differs")
        own = [r for r in declarations.values() if r["module"] == owner]
        require(row["declarations"] == len(own) > 0
                and row["private"] == sum(r["private"] for r in own)
                and row["required_public"] == sum(o == owner for o, _ in HEADS.values()),
                "Actual-origin counts differ: " + owner)
        for field in ("declarations", "private", "required_public"):
            integer(row[field], "origin " + field)
    summary = rows["SUMMARY"][0]
    require(set(summary) == {"origins", "declarations", "private", "required_public", "distinct_axioms"},
            "Exhaustive summary schema differs")
    require(summary["origins"] == 21 and summary["required_public"] == 135
            and summary["declarations"] == len(declarations)
            and summary["private"] == sum(r["private"] for r in declarations.values()),
            "Exhaustive summary counts differ")
    for field in ("origins", "declarations", "private", "required_public"):
        integer(summary[field], "summary " + field)
    require(axiom_set(summary["distinct_axioms"], "summary") == observed,
            "Exhaustive recursive-axiom union differs")
    return {"public": public, "declarations": declarations, "origins": origins,
            "structures": structures, "summary": summary,
            "public_type_sha256": {n: sha(row["type"].encode()) for n, row in public.items()}}


def reconstruct_type(value):
    """Recover the exact constructor object graph with shared Python tuples.

    This is data reconstruction, not Lean type checking. Strict Lean Expr.equal
    and canonical re-encoding are checked by the source-bound native producer.
    No display-name normalization or alpha-equivalence is applied here.
    """
    verify_type_dag(value)
    payload = decode(value.encode())
    names = []
    for row in payload["names"]:
        tag = row[0]
        names.append((tag,) if tag == "anonymous" else (tag, names[row[1]], row[2]))
    levels = []
    for row in payload["levels"]:
        tag = row[0]
        if tag == "zero": node = (tag,)
        elif tag == "param": node = (tag, names[row[1]])
        else: node = (tag, *(levels[index] for index in row[1:]))
        levels.append(node)
    expressions = []
    for row in payload["expressions"]:
        tag = row[0]
        if tag in {"bvar", "litNat", "litStr"}: node = (tag, row[1])
        elif tag == "sort": node = (tag, levels[row[1]])
        elif tag == "const": node = (tag, names[row[1]], tuple(levels[i] for i in row[2]))
        elif tag == "app": node = (tag, expressions[row[1]], expressions[row[2]])
        elif tag in {"lam", "forallE"}:
            node = (tag, names[row[1]], expressions[row[2]], expressions[row[3]], row[4])
        elif tag == "letE":
            node = (tag, names[row[1]], expressions[row[2]], expressions[row[3]], expressions[row[4]], row[5])
        elif tag == "proj": node = (tag, names[row[1]], row[2], expressions[row[3]])
        else: raise ValueError("Unsupported constructor after validated DAG")
        expressions.append(node)
    return expressions[payload["root"]], tuple(names[i] for i in payload["universe_parameters"])


def transcript_self_test():
    import copy
    graph = {"schema": DAG_SCHEMA, "names": [], "levels": [["zero"]],
             "expressions": [["sort", 0]], "root": 0, "universe_parameters": []}
    encoded = json.dumps(graph, separators=(",", ":"))
    assert reconstruct_type(encoded) == (("sort", ("zero",)), ())
    huge_natural = 2 ** 1024 + 17
    literal_graph = {"schema": DAG_SCHEMA, "names": [], "levels": [],
        "expressions": [["litNat", huge_natural]], "root": 0, "universe_parameters": []}
    literal_encoding = json.dumps(literal_graph, separators=(",", ":"))
    assert reconstruct_type(literal_encoding) == (("litNat", huge_natural), ())
    rows = {kind: [] for kind in ("PUBLIC", "AXIOMS", "ORIGIN", "SUMMARY")}
    for name, (owner, kind) in HEADS.items():
        rows["PUBLIC"].append({"name": name, "module": owner, "kind": kind, "level_parameters": [],
            "type_fingerprint": 17, "type_encoding": DAG_SCHEMA, "type_roundtrip": True,
            "type_reencoding": True, "type": encoded})
        rows["AXIOMS"].append({"name": name, "module": owner, "kind": kind,
            "private": False, "required_public": True, "axioms": sorted(STD3)})
    for owner in sorted(OWNERS):
        rows["AXIOMS"].append({"name": "_private." + owner + ".0.fixture", "module": owner,
            "kind": "definition", "private": True, "required_public": False, "axioms": []})
        count = sum(o == owner for o, _ in HEADS.values())
        rows["ORIGIN"].append({"module": owner, "declarations": count + 1,
                              "private": 1, "required_public": count})
    rows["SUMMARY"].append({"origins": 21, "declarations": 156, "private": 21,
                            "required_public": 135, "distinct_axioms": sorted(STD3)})
    assert verify_rows(rows)["summary"]["declarations"] == 156
    failures = []
    changes = [
        ("missing public head", lambda r: r["PUBLIC"].pop()),
        ("duplicate public head", lambda r: r["PUBLIC"].append(r["PUBLIC"][0])),
        ("missing origin", lambda r: r["ORIGIN"].pop()),
        ("missing private declaration", lambda r: r["AXIOMS"].pop()),
        ("foreign axiom", lambda r: r["AXIOMS"][0]["axioms"].append("sorryAx")),
        ("legacy type fields", lambda r: r["PUBLIC"][0].pop("type_encoding")),
        ("roundtrip false", lambda r: r["PUBLIC"][0].update(type_roundtrip=False)),
        ("roundtrip integer", lambda r: r["PUBLIC"][0].update(type_roundtrip=1)),
        ("reencoding false", lambda r: r["PUBLIC"][0].update(type_reencoding=False)),
        ("wrong actual origin", lambda r: r["AXIOMS"][0].update(module=PREFIX + "Other")),
        ("wrong public kind", lambda r: r["PUBLIC"][0].update(kind="axiom")),
        ("private count mismatch", lambda r: r["SUMMARY"][0].update(private=0)),
        ("wrong required flag", lambda r: r["AXIOMS"][0].update(required_public=False)),
        ("wrong private flag", lambda r: r["AXIOMS"][-1].update(private=False)),
        ("extra summary", lambda r: r["SUMMARY"].append(r["SUMMARY"][0])),
    ]
    for label, mutate in changes:
        altered = copy.deepcopy(rows)
        mutate(altered)
        try: verify_rows(altered)
        except (ValueError, KeyError, TypeError): failures.append(label)
        else: raise AssertionError("Malformed transcript accepted: " + label)
    lines = "\n".join(MARKER + kind + " " + json.dumps(row) for kind, values in rows.items() for row in values)
    assert verify_rows(read_rows(lines.encode()))["summary"]["required_public"] == 135
    return {"fixture_only": True, "positive_transcripts": 1, "rejections": failures}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path)
    parser.add_argument("--audit-source", type=Path)
    parser.add_argument("--output-dir", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        print(json.dumps({"fixture_only": True, "dag": dag_self_test(),
                          "transcript": transcript_self_test()}, sort_keys=True))
        return
    require(args.log is not None and args.audit_source is not None and args.output_dir is not None,
            "Supply --log, --audit-source and --output-dir for actual evidence")
    require(args.log.is_file() and args.log.stat().st_size <= MAX_LOG, "Missing/oversize Audit log")
    source = args.audit_source.read_bytes()
    check_source_scope(source.decode("utf-8"))
    data = args.log.read_bytes()
    result = verify_rows(read_rows(data))
    output = args.output_dir
    write_json(output / "complete-public-types.json", result["public"])
    write_json(output / "public-type-structures.json", result["structures"])
    write_json(output / "actual-origin-declarations.json", result["declarations"])
    write_json(output / "actual-origin-summaries.json", result["origins"])
    write_json(output / "public-type-sha256.json", result["public_type_sha256"])
    summary = {"schema": "continuation-homotopy-small-energy-audit-scan-f15f/v1",
        "action": ACTION, "audit_log_sha256": sha(data), "audit_source_sha256": sha(source),
        "type_encoding": DAG_SCHEMA, "transcript_complete": True, **result["summary"],
        "acceptance": "transcript-validated; source-bound-fresh-compiler-and-independent-original-contract-review-still-required"}
    write_json(output / "audit-scan.json", summary)
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
