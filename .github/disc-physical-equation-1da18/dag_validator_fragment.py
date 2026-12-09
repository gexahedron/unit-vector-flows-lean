# Development fragment; not an original-artifact verifier or acceptance record.
import json
from collections import Counter

def require(condition, message):
    if not condition:
        raise ValueError(message)

def integer(value, label, minimum=0):
    require(type(value) is int and value >= minimum, "Invalid " + label)
    return value

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def decode(data):
    return json.loads(data, object_pairs_hook=unique_object,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Nonfinite JSON: " + value)))

DAG_SCHEMA = "disc-physical-equation-expr-dag-1da18/v1"
MAX_TYPE_BYTES = 4 * 1024**2
MAX_DAG_NODES = 200000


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

    # Exact structural components, not potentially ambiguous Name.toString output.
    def name_components(node):
        components = []
        while names[node][0] != "anonymous":
            tag, parent, component = names[node]
            components.append([tag, component])
            node = parent
        components.reverse()
        return components

    binders, conclusion = [], root
    while expressions[conclusion][0] == "forallE":
        _, name, domain, body, kind = expressions[conclusion]
        binders.append({"name": name_components(name), "kind": kind, "type_node": domain})
        conclusion = body
    return {"schema": DAG_SCHEMA, "names": len(names), "levels": len(levels),
            "expressions": len(expressions), "root": root, "closed": True,
            "metadata_nodes": 0, "constructor_counts": dict(sorted(constructor_counts.items())),
            "universe_parameters": [name_components(n) for n in universe_ids],
            "outer_binders": binders, "conclusion_node": conclusion}
