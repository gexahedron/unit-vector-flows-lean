#!/usr/bin/env python3
"""Independent, actual-run-only compact/DAG diagnostic; never grants acceptance."""
import hashlib
import json
from pathlib import Path
import zipfile
from collections import Counter, defaultdict

ROOT = Path("/tmp/jain-1da18/dag-compact/evidence")
REPO = Path("/tmp/jain-1da18/repo")
ZIP = ROOT.parent / "original.zip"
PROOF = "5f1978d14fd9caef9506e1492b15a154604e0185"
ENCODING = "disc-physical-equation-expr-dag-1da18/v1"
PREFIX = "JainFirst.Unconditional.DiscPhysicalEquation."
CREDIT = "JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity"
SOURCES = {
    PREFIX+"OrdinaryGeometry":"141c6a304eb8732e8fe265c17ca81360f5870f2611b8b7a87f6c9f873eb90fe2",
    PREFIX+"OrdinaryNative":"4e43901495365be24b7ac6e739d5ac5afe975b52b62dc2e0626ee17044f0bf8d",
    PREFIX+"Ordinary":"8e3a1aec62818694f313f28d5ff14ce7aff72b0dcbd81ea18b6a3afd254d9a37",
    PREFIX+"Trine":"91fe2f7b234bf190a90bb07509ee34c923e00476c9c99da9fa319d14dd0fea29",
    PREFIX+"Consumer":"5bed292ecdf0b800b332dadbd859db641d3c7484c7979ca4eab7bbead582eb8b",
    PREFIX+"Audit":"1e3e8d9efa03706985f8dea12f3d23326bf5bcf9c2de3074d217965d6765a41e",
    CREDIT:"d10e52b075c55867dddc870ccc67db2579749e8337ebaf17624c6a1bd7991e77",
}
HEADS = {PREFIX+n:PREFIX+m for n,m in [
    ("ordinary_tube_coefficient_domain","OrdinaryGeometry"),
    ("ordinary_tube_coordinate_smooth","OrdinaryGeometry"),
    ("ordinary_tube_background_smooth","OrdinaryGeometry"),
    ("ordinary_tube_pair_geometry","OrdinaryGeometry"),
    ("ordinary_native_zero_equation","OrdinaryNative"),
    ("ordinary_regional_zero_equation","Ordinary"),
    ("localS_regional_zero_equation","Trine"),
    ("Consumer.original_ordinary_correction_maps_equation","Consumer"),
    ("Consumer.original_trine_correction_maps_equation","Consumer"),
    ("Consumer.original_empty_stage_zero_equation","Consumer"),
]}
HEADS["JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_regular"] = CREDIT
AXIOMS = {"propext","Classical.choice","Quot.sound"}
SUFFIXES = {".olean",".olean.private",".olean.server",".ilean",".ir",".ir.sig"}

def check(value, message):
    if not value:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def unique(pairs):
    out = {}
    for key,value in pairs:
        check(key not in out, "duplicate JSON key")
        out[key] = value
    return out

def decode(raw):
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda _: (_ for _ in ()).throw(ValueError("nonfinite JSON")))

def nat(value):
    check(type(value) is int and value >= 0, "non-Nat field")
    return value

def ref(value, limit):
    check(nat(value) < limit, "forward or absent DAG reference")
    return value

def graph(row):
    check(row["type_encoding"] == ENCODING and row["type_roundtrip"] is True, "wrong encoding/roundtrip")
    d = decode(row["type"])
    check(set(d) == {"schema","names","levels","expressions","root","universe_parameters"} and
          d["schema"] == ENCODING, "wrong DAG object")
    names = d["names"]
    exact_names = []
    for i,r in enumerate(names):
        check(isinstance(r,list) and r, "invalid Name row")
        if r[0] == "anonymous":
            check(len(r)==1, "anonymous arity")
            value = ()
        elif r[0] in {"str","num"}:
            check(len(r)==3, "Name arity")
            parent = exact_names[ref(r[1],i)]
            check(type(r[2]) is str if r[0]=="str" else type(r[2]) is int and r[2]>=0, "Name payload")
            value = parent + ((r[0],r[2]),)
        else:
            raise ValueError("unrecognized Name constructor")
        exact_names.append(value)
    check(len(set(exact_names)) == len(exact_names), "noncanonical duplicate Name")
    # These eleven actual theorem types are monomorphic; do not generalize this profile.
    check(d["levels"] == [["zero"],["succ",0]] and
          d["universe_parameters"] == row["level_parameters"] == [], "actual universe profile changed")
    exprs = d["expressions"]
    needs,children = [],[]
    tags = Counter()
    constants = set()
    for i,e in enumerate(exprs):
        check(isinstance(e,list) and e, "invalid Expr row")
        tag=e[0]; tags[tag]+=1; kids=[]; need=0
        if tag=="bvar":
            check(len(e)==2, "bvar arity"); need=nat(e[1])+1
        elif tag=="sort":
            check(len(e)==2, "sort arity"); ref(e[1],len(d["levels"]))
        elif tag=="const":
            check(len(e)==3 and type(e[2]) is list, "const arity")
            constants.add(exact_names[ref(e[1],len(names))])
            for level in e[2]: ref(level,len(d["levels"]))
        elif tag=="app":
            check(len(e)==3, "app arity"); kids=[ref(e[1],i),ref(e[2],i)]
            need=max(needs[k] for k in kids)
        elif tag in {"lam","forallE"}:
            check(len(e)==5 and e[4] in {"default","implicit","strictImplicit","instImplicit"}, "binder payload")
            ref(e[1],len(names)); kids=[ref(e[2],i),ref(e[3],i)]
            need=max(needs[kids[0]],max(0,needs[kids[1]]-1))
        elif tag=="letE":
            check(len(e)==6 and type(e[5]) is bool, "let nondep/arity")
            ref(e[1],len(names)); kids=[ref(e[2],i),ref(e[3],i),ref(e[4],i)]
            need=max(needs[kids[0]],needs[kids[1]],max(0,needs[kids[2]]-1))
        elif tag=="litNat":
            check(len(e)==2, "literal arity"); nat(e[1])
        elif tag=="litStr":
            check(len(e)==2 and type(e[1]) is str, "string literal")
        elif tag=="proj":
            check(len(e)==4, "projection arity"); ref(e[1],len(names)); nat(e[2])
            kids=[ref(e[3],i)]; need=needs[kids[0]]
        else:
            raise ValueError("open, metadata or unknown Expr constructor: "+str(tag))
        needs.append(need); children.append(kids)
    root=ref(d["root"],len(exprs))
    check(needs[root]==0, "loose bound variable in complete type")
    seen=set(); queue=[root]
    while queue:
        node=queue.pop()
        if node not in seen:
            seen.add(node); queue.extend(children[node])
    check(len(seen)==len(exprs), "unreachable expression rows")
    return {"type_sha256":sha(row["type"].encode()),"type_bytes":len(row["type"].encode()),
            "names":len(names),"levels":len(d["levels"]),"expressions":len(exprs),
            "root":root,"expression_tags":dict(tags),"root_loose_bound_variables":0,
            "all_expression_rows_reachable":True,"strict_name_constructors_preserved":True}

def main():
    check(ZIP.stat().st_size==112089012, "actual compact ZIP size")
    with ZIP.open("rb") as stream:
        h=hashlib.file_digest(stream,"sha256").hexdigest()
    check(h=="ba2d801b1f3f68774774d92e2a03548d51398358a6341e93645b18e49313dfec","actual compact ZIP digest")
    inventory=decode((ROOT/"inventory.json").read_bytes())
    with zipfile.ZipFile(ZIP) as z:
        names=z.namelist()
        check(len(names)==len(set(names)) and set(names)==set(inventory)|{"inventory.json"},"compact ZIP inventory")
        check(z.read("inventory.json")==(ROOT/"inventory.json").read_bytes(),"selected inventory differs")
        for path in ROOT.rglob("*"):
            if path.is_file() and path.name!="inventory.json":
                rel=path.relative_to(ROOT).as_posix()
                raw=path.read_bytes()
                check(rel in inventory and sha(raw)==inventory[rel] and z.read(rel)==raw,
                      "selected original compact body differs: "+rel)
    records=defaultdict(list)
    audit_path=ROOT/"run/logs"/(PREFIX+"Audit.log")
    raw=audit_path.read_bytes()
    for line in raw.decode().splitlines():
        check(line.startswith("DISC_PHYSICAL_EQUATION_"),"unexpected fresh audit line")
        tag,value=line[len("DISC_PHYSICAL_EQUATION_"):].split(" ",1)
        check(tag in {"PUBLIC","AXIOMS","ORIGIN","TOTAL"},"unknown audit row")
        records[tag].append(decode(value))
    check({k:len(v) for k,v in records.items()}=={"PUBLIC":11,"AXIOMS":75,"ORIGIN":6,"TOTAL":1},"actual audit counts")
    public={r["name"]:r for r in records["PUBLIC"]}
    declarations={r["name"]:r for r in records["AXIOMS"]}
    origins={r["module"]:r for r in records["ORIGIN"]}
    check(set(public)==set(HEADS) and len(declarations)==75 and
          set(origins)==set(SOURCES)-{PREFIX+"Audit"},"actual head/origin inventory")
    graphs={}
    for name,row in public.items():
        check(row["module"]==HEADS[name] and row["kind"]=="theorem","public origin/kind")
        decl=declarations[name]
        check(decl["module"]==row["module"] and decl["kind"]==row["kind"] and
              decl["type_fingerprint"]==row["type_fingerprint"] and
              decl["required_public"] is True and decl["exported"] is True and decl["private"] is False,
              "public head/declaration binding")
        graphs[name]=graph(row)
    for row in declarations.values():
        check(row["module"] in origins and row["kind"]!="axiom" and set(row["axioms"])<=AXIOMS,"foreign origin/axiom")
    count_fields=["declarations","private","exported","required_public","required_theorems","required_definitions","required_inductives"]
    for owner,row in origins.items():
        ds=[r for r in declarations.values() if r["module"]==owner]
        expected={"declarations":len(ds),"private":sum(r["private"] for r in ds),
                  "exported":sum(r["exported"] for r in ds),
                  "required_public":sum(r["required_public"] for r in ds),
                  "required_theorems":sum(r["required_public"] and r["kind"]=="theorem" for r in ds),
                  "required_definitions":0,"required_inductives":0}
        check(all(row[k]==v for k,v in expected.items()),"origin counts")
        check(set(row["distinct_axioms"])==set().union(*(set(d["axioms"]) for d in ds)),"origin axioms")
    total=records["TOTAL"][0]
    check(all(total[k]==sum(r[k] for r in origins.values()) for k in count_fields),"total counts")
    check(total["modules"]==6 and set(total["allowed_axioms"])==set(total["distinct_axioms"])==AXIOMS,"total axiom set")
    plan=decode((ROOT/"run/plan.json").read_bytes())
    check(plan["source_commit"]==PROOF and plan["source_sha256"]==SOURCES and
          set(plan["roots"])==set(SOURCES) and plan["whole_project"] is False,"actual proof/source plan")
    strict=decode((ROOT/"run/strict-results.json").read_bytes())
    check(len(strict["records"])==7 and {r["module"] for r in strict["records"]}==set(SOURCES),"fresh root list")
    output_count=0;elapsed={}
    for row in strict["records"]:
        module=row["module"]; rel=module.replace(".","/")+".lean"
        check(row["status"]=="passed" and row["exit_code"]==0 and row["inputs_stable"] is True and
              row["source_sha256"]==SOURCES[module],"fresh source result")
        check(sha((ROOT/"source"/rel).read_bytes())==sha((REPO/rel).read_bytes())==SOURCES[module],"exact reviewed source body")
        check("-DwarningAsError=true" in row["compiler_command"],"strict warnings missing")
        check(sha((ROOT/"run/logs"/(module+".log")).read_bytes())==row["log_sha256"],"fresh log binding")
        expected={"strict/"+module.replace(".","/")+s for s in SUFFIXES}
        check(set(row["outputs_sha256"])==expected,"six-companion profile")
        for name,digest in row["outputs_sha256"].items():
            check(sha((ROOT/"run"/name).read_bytes())==digest,"fresh output changed")
            output_count+=1
        elapsed[module]=row["elapsed_seconds"]
    check(output_count==42,"fresh output total")
    report={"schema":"disc-physical-equation-independent-actual-compact-diagnostic-1da18/v1",
            "result":"actual-compact-source-root-dag-structure-consistent",
            "acceptance":"none; full original-checkpoint receiver and independent original-contract acceptance still required",
            "source_commit":PROOF,"run_id":48289869307,"compact_artifact_id":16279796090,
            "compact_zip_sha256":h,"compact_zip_bytes":ZIP.stat().st_size,
            "audit_log_sha256":sha(raw),"audit_log_bytes":len(raw),
            "source_sha256":SOURCES,"fresh_roots":sorted(SOURCES),"fresh_output_companions":42,
            "audit_summary":total,"origins":origins,"actual_types":graphs,"elapsed_seconds":elapsed,
            "checker_sha256":sha(Path(__file__).read_bytes()),
            "checks_are_independent_of_receiver_implementation":True,
            "full_original_checkpoint_checked":False,"mathematical_status_changed":False}
    output=Path("/tmp/jain-1da18/recovery/actual-compact-review.json")
    output.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(json.dumps({"result":report["result"],"types":len(graphs),"declarations":len(declarations),
                      "roots":len(SOURCES),"output_companions":output_count,"report":str(output)}))

if __name__=="__main__":
    main()
