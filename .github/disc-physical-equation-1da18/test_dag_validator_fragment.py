#!/usr/bin/env python3
"""Development tests only; no compiler, artifact, or mathematical acceptance."""
import copy
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).parent
spec = importlib.util.spec_from_file_location("dag_fragment", HERE / "dag_validator_fragment.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
verify = module.verify_type_dag
schema = module.DAG_SCHEMA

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
assert details["expressions"] == 12 and details["universe_parameters"] == [[["str", "u"]]]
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
print(json.dumps({"schema": "disc-physical-equation-dag-component-tests-1da18/v1",
                  "fixture_only": True, "positive_cases": 5,
                  "rejected_cases": len(failures), "rejections": failures}, indent=2))
