#!/usr/bin/env python3
"""Independent read-only audit decoding aid. Successful checks are not mathematical acceptance."""
import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

SCHEMA = "relative-homotopy-chart-cover-expr-dag-b80f/v1"
PREFIX = "RELATIVE_HOMOTOPY_CHART_COVER_"
EXPECTED = json.loads(Path("/tmp/b80f-independent-audit-expected.json").read_text())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def natural(value):
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0

def ref(value, array, message):
    require(natural(value) and value < len(array), message)
    return array[value]

def dag(payload):
    d = json.loads(payload)
    require(d.get("schema") == SCHEMA, "DAG schema")
    require(set(d) == {"schema", "names", "levels", "expressions", "root", "universe_parameters"}, "DAG fields")
    names = []
    for row in d["names"]:
        require(isinstance(row, list) and row, "Name row")
        if row == ["anonymous"]:
            name = ()
        elif len(row) == 3 and row[0] in {"str", "num"}:
            p = ref(row[1], names, "Name parent")
            require(isinstance(row[2], str) if row[0] == "str" else natural(row[2]), "Name component")
            name = p + ((row[0], row[2]),)
        else:
            raise ValueError("Unsupported Name row")
        names.append(name)
    levels, level_parameters = [], set()
    for row in d["levels"]:
        require(isinstance(row, list) and row, "Level row")
        if row == ["zero"]:
            level = "0"
        elif len(row) == 2 and row[0] == "succ":
            level = "succ(" + ref(row[1], levels, "Level successor") + ")"
        elif len(row) == 3 and row[0] in {"max", "imax"}:
            level = row[0] + "(" + ref(row[1], levels, "Level left") + "," + ref(row[2], levels, "Level right") + ")"
        elif len(row) == 2 and row[0] == "param":
            name = ref(row[1], names, "Level parameter")
            level_parameters.add(name)
            level = name_text(name)
        else:
            raise ValueError("Unsupported Level row")
        levels.append(level)
    parameters = [ref(x, names, "Universe parameter") for x in d["universe_parameters"]]
    require(len(set(parameters)) == len(parameters), "Duplicate universe parameter")
    require(level_parameters <= set(parameters), "Undeclared universe parameter")
    depth, constants, tags = [], set(), Counter()
    binders = {"default", "implicit", "strictImplicit", "instImplicit"}
    for row in d["expressions"]:
        require(isinstance(row, list) and row, "Expression row")
        tag = row[0]
        tags[tag] += 1
        if tag == "bvar" and len(row) == 2:
            require(natural(row[1]), "Bound variable index")
            need = row[1] + 1
        elif tag == "sort" and len(row) == 2:
            ref(row[1], levels, "Sort level")
            need = 0
        elif tag == "const" and len(row) == 3:
            name = ref(row[1], names, "Constant name")
            require(isinstance(row[2], list), "Constant levels")
            for index in row[2]:
                ref(index, levels, "Constant level")
            constants.add(name_text(name))
            need = 0
        elif tag == "app" and len(row) == 3:
            need = max(ref(row[1], depth, "Application function"), ref(row[2], depth, "Application argument"))
        elif tag in {"lam", "forallE"} and len(row) == 5:
            ref(row[1], names, "Binder name")
            require(row[4] in binders, "Binder kind")
            need = max(ref(row[2], depth, "Binder type"), max(0, ref(row[3], depth, "Binder body") - 1))
        elif tag == "letE" and len(row) == 6:
            ref(row[1], names, "Let name")
            require(isinstance(row[5], bool), "Let nondependency flag")
            need = max(ref(row[2], depth, "Let type"), ref(row[3], depth, "Let value"), max(0, ref(row[4], depth, "Let body") - 1))
        elif tag == "litNat" and len(row) == 2:
            require(natural(row[1]), "Literal natural")
            need = 0
        elif tag == "litStr" and len(row) == 2:
            require(isinstance(row[1], str), "Literal string")
            need = 0
        elif tag == "proj" and len(row) == 4:
            ref(row[1], names, "Projection structure")
            require(natural(row[2]), "Projection field")
            need = ref(row[3], depth, "Projection body")
        else:
            raise ValueError("Unsupported expression row: " + repr(row))
        depth.append(need)
    require(ref(d["root"], depth, "Expression root") == 0, "Loose bound variable at root")
    return d, names, levels, {"name_nodes":len(names), "level_nodes":len(levels), "expression_nodes":len(depth), "expression_tags":dict(tags), "universe_parameters":[name_text(n) for n in parameters], "constants":sorted(constants), "closed":True}

def name_text(name):
    return ".".join(str(v) if k == "num" else v for k, v in name) or "_"

def render(d, names, levels, limit=2000000):
    """Render every application argument and binder; never truncate silently."""
    pieces, size = [], 0
    def emit(s):
        nonlocal size
        size += len(s)
        require(size <= limit, "Full rendering exceeds explicit limit; inspect original DAG separately")
        pieces.append(s)
    def go(index, ctx):
        row = d["expressions"][index]
        tag = row[0]
        if tag == "bvar":
            require(row[1] < len(ctx), "Rendering loose variable")
            emit(ctx[-1-row[1]])
        elif tag == "sort":
            emit("Sort(" + levels[row[1]] + ")")
        elif tag == "const":
            emit(name_text(names[row[1]]))
            if row[2]:
                emit(".{" + ",".join(levels[x] for x in row[2]) + "}")
        elif tag == "app":
            args, head = [], index
            while d["expressions"][head][0] == "app":
                app = d["expressions"][head]
                args.append(app[2])
                head = app[1]
            emit("(")
            go(head, ctx)
            for arg in reversed(args):
                emit(" ")
                go(arg, ctx)
            emit(")")
        elif tag in {"lam", "forallE"}:
            binder = name_text(names[row[1]]) + "#" + str(len(ctx))
            emit("(" + ("fun" if tag == "lam" else "forall") + " " + row[4] + " " + binder + " : ")
            go(row[2], ctx)
            emit(" => " if tag == "lam" else ", ")
            go(row[3], ctx + [binder])
            emit(")")
        elif tag == "letE":
            binder = name_text(names[row[1]]) + "#" + str(len(ctx))
            emit("(let " + binder + " : ")
            go(row[2], ctx)
            emit(" := ")
            go(row[3], ctx)
            emit("; ")
            go(row[4], ctx + [binder])
            emit(")")
        elif tag == "litNat":
            emit(str(row[1]))
        elif tag == "litStr":
            emit(json.dumps(row[1], ensure_ascii=False))
        elif tag == "proj":
            emit("(proj " + name_text(names[row[1]]) + " " + str(row[2]) + " ")
            go(row[3], ctx)
            emit(")")
    go(d["root"], [])
    return "".join(pieces)

def groups(text):
    pattern = re.compile(PREFIX + r"(PUBLIC|DEFINITION|AXIOMS|ORIGIN|TOTAL)\s+")
    decoder = json.JSONDecoder()
    result, current = [], []
    for match in pattern.finditer(text):
        obj, end = decoder.raw_decode(text, match.end())
        current.append((match.group(1), obj))
        if match.group(1) == "TOTAL":
            result.append(current)
            current = []
    require(not current, "Incomplete trailing audit group")
    require(result, "No complete audit group")
    return result

def unique(records, key):
    output = {}
    for row in records:
        require(row[key] not in output, "Duplicate " + key + ": " + row[key])
        output[row[key]] = row
    return output

def check_group(group, render_dir=None):
    by_kind = {k:[v for kind,v in group if kind == k] for k in ["PUBLIC","DEFINITION","AXIOMS","ORIGIN","TOTAL"]}
    expected = {r["name"]:r for r in EXPECTED}
    public = unique(by_kind["PUBLIC"], "name")
    definitions = unique(by_kind["DEFINITION"], "name")
    axioms = unique(by_kind["AXIOMS"], "name")
    origins = unique(by_kind["ORIGIN"], "module")
    require(set(public) == set(expected), "Full public inventory differs")
    require(set(definitions) == {n for n,r in expected.items() if r["kind"] == "definition"}, "Definition body inventory differs")
    require(set(origins) == {r["module"] for r in EXPECTED}, "Origin module inventory differs")
    require(len(by_kind["TOTAL"]) == 1, "Total inventory")
    details = []
    for name, row in public.items():
        require(row["module"] == expected[name]["module"] and row["kind"] == expected[name]["kind"], "Public module/kind mismatch")
        require(row["type_roundtrip"] is True and row["type_encoding"] == SCHEMA, "Public lossless encoding flag")
        d, names, levels, stats = dag(row["type"])
        require(stats["universe_parameters"] == row["level_parameters"], "Public universe parameter names")
        require(name in axioms and axioms[name]["module"] == row["module"] and axioms[name]["kind"] == row["kind"] and axioms[name]["type_fingerprint"] == row["type_fingerprint"], "Public/actual-origin binding mismatch")
        require(axioms[name]["required_public"] is True and axioms[name]["exported"] is True and axioms[name]["private"] is False, "Required declaration not public")
        info = {"name":name,"module":row["module"],"kind":row["kind"],"type":stats,"type_fingerprint_decimal":str(row["type_fingerprint"])}
        if render_dir:
            (render_dir / (name + ".type.txt")).write_text(render(d,names,levels) + "\n")
        if name in definitions:
            body = definitions[name]
            require(body["module"] == row["module"], "Definition module")
            require(body["body_roundtrip"] is True and body["body_encoding"] == SCHEMA, "Definition lossless encoding flag")
            bd,bn,bl,bs = dag(body["body"])
            require(bs["universe_parameters"] == body["level_parameters"] == row["level_parameters"], "Definition universes")
            info["body"] = bs
            info["body_fingerprint_decimal"] = str(body["body_fingerprint"])
            if render_dir:
                (render_dir / (name + ".body.txt")).write_text(render(bd,bn,bl) + "\n")
        details.append(info)
    for name,row in axioms.items():
        require(row["module"] in origins, "Foreign origin")
        require(isinstance(row["private"],bool) and isinstance(row["exported"],bool) and isinstance(row["required_public"],bool), "Origin flag")
        require(row["required_public"] == (name in expected), "Required public flag differs")
        require(len(row["axioms"]) == len(set(row["axioms"])) and set(row["axioms"]) <= ALLOWED, "Unexpected or duplicate recursive axiom")
    def counts(rows, required):
        kinds=Counter(row["kind"] for row in required)
        return {"declarations":len(rows), "private":sum(r["private"] for r in rows), "exported":sum(r["exported"] for r in rows), "required_public":len(required), "required_theorems":kinds["theorem"], "required_definitions":kinds["definition"], "required_inductives":kinds["inductive"], "required_constructors":kinds["constructor"], "distinct_axioms":sorted(set(a for r in rows for a in r["axioms"]))}
    for module,row in origins.items():
        c=counts([r for r in axioms.values() if r["module"]==module],[r for r in EXPECTED if r["module"]==module])
        require(all((set(row[k])==set(v) and len(row[k])==len(v)) if k=="distinct_axioms" else row[k]==v for k,v in c.items()), "Origin count/axiom reconciliation: "+module)
    total=by_kind["TOTAL"][0]
    c=counts(list(axioms.values()),EXPECTED)
    require(all((set(total[k])==set(v) and len(total[k])==len(v)) if k=="distinct_axioms" else total[k]==v for k,v in c.items()), "Total count/axiom reconciliation")
    require(total["modules"]==len(origins) and set(total["allowed_axioms"])==ALLOWED and len(total["allowed_axioms"])==len(ALLOWED), "Total modules/allowlist")
    return {"status":"mechanical-decoding-and-inventory-checks-passed-manual-mathematical-review-required", "mathematical_acceptance":False, "public_heads":len(public), "definition_bodies":len(definitions), "constructor_types":sum(r["kind"]=="constructor" for r in EXPECTED), "total":total, "origins":list(origins.values()), "declaration_details":details}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("input")
    parser.add_argument("--expected-sha256")
    parser.add_argument("--output",required=True)
    parser.add_argument("--render-directory")
    args=parser.parse_args()
    raw=Path(args.input).read_bytes()
    sha=hashlib.sha256(raw).hexdigest()
    if args.expected_sha256:
        require(sha==args.expected_sha256,"Original log hash mismatch")
    output=Path(args.output)
    require(not output.exists(),"Refuse to overwrite output")
    parsed=groups(raw.decode("utf-8"))
    rd=None
    if args.render_directory:
        rd=Path(args.render_directory)
        rd.mkdir(exist_ok=False)
    checked=[]
    for i,group in enumerate(parsed):
        sub=None
        if rd:
            sub=rd/str(i)
            sub.mkdir()
        checked.append(check_group(group,sub))
    result={"input_sha256":sha,"input_bytes":len(raw),"complete_audit_groups":len(parsed),"groups":checked,"qualification":"Independent mechanical decoding only. Full mathematical interpretation and source/receipt/archive provenance acceptance remain separate."}
    with output.open("x") as stream:
        json.dump(result,stream,ensure_ascii=False,indent=2)
        stream.write("\n")
    print(json.dumps({"input_sha256":sha,"input_bytes":len(raw),"groups":len(parsed),"inventories":[{"public":x["public_heads"],"bodies":x["definition_bodies"],"constructors":x["constructor_types"],"origins":len(x["origins"]),"declarations":x["total"]["declarations"]} for x in checked],"mathematical_acceptance":False}))

if __name__=="__main__":
    main()
