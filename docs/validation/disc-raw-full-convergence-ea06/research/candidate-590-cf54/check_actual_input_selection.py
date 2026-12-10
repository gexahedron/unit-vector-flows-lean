#!/usr/bin/env python3
"""Bounded actual590 selection/zero-count checks; no renderer, Lean or source-body fetch."""
from pathlib import Path
import ast
import copy
import gzip
import hashlib
import inspect
import json
import types

ROOT = Path("/home/agent/ea06-gap-review-590-candidate")
TREES = Path("/home/agent/ea06-gap-review-809-union")
BASE = Path("/home/agent/jain-rawdisc-ea06/baseline-success-48653606630-attempt-1/files")
PRIOR = Path("/home/agent/jain-rawdisc-ea06/candidate-failure-48645453870-attempt-1/extracted")
PREFIX = "docs/validation/disc-raw-full-convergence-ea06/"
MAIN = "5907574e157efc2929daefc55752d7161cc79677"
PROOF = "cf54ead3f85dcc25709e95a5079e4182fee5bf8a"
WRAPPER_SHA = "e89d8c0fef035184f0ea546c30056cb1dbe8d35dc605fc43d68dd447e5152ecc"
PREPARER_SHA = "beacab630b6381b31ba0c1e9ceb685afacf527ee1b1a707d536e07ef58fe07a9"
REPORT = PREFIX + "full-packet-verification-report.json.gz"
seen = {}
def sha(b):
    return hashlib.sha256(b).hexdigest()
def read(path, expected=None):
    raw = path.read_bytes()
    if expected is not None:
        assert sha(raw) == expected, str(path)
    seen[str(path)] = sha(raw)
    return raw

source = read(ROOT/"hosted_wrapper.py",WRAPPER_SHA)
preparer = read(ROOT/"preparer.py",PREPARER_SHA)
baseline_raw = read(BASE/"baseline-inputs.json","10fc2029b3455c124981951f268d4ba1a5209d73b508a56aeb0943ec8cb07df4")
baseline = json.loads(baseline_raw)
baseline_report = json.loads(read(BASE/"baseline-render-report.json","992456ff767c2695e1d270119d9d1f4deb7d4e3a3b0b00f6e45033e6e9633b97"))
admission_raw = read(ROOT/"admission.json","a489f0fbc96d2c6c1b4779513e48c2c6f69b51fd7c3d3f505a5a4fd248003e14")
admission = json.loads(admission_raw)
evidence = {}
for key,row in admission["records"].items():
    path = ROOT/"archive-review.json" if key=="archive_preservation_review" else PRIOR/"accepted-evidence"/row["path"]
    evidence[row["path"]] = read(path,row["sha256"])
evidence[PREFIX+"README.md"] = read(ROOT/"guide.md","06d4c8bffcc8a22784a5c85511c4ebaea8a3680b832ce1fcc3ed42cd73e1f9a0")
assert len(evidence)==6
report_raw = gzip.decompress(evidence[REPORT])
assert sha(report_raw)=="0d71333e7995fd0118b74430cb5151f179fa6119eaede3955805e8fca959760b"
report = json.loads(report_raw)
pins = report["pinned_git_sources"]
mt = json.loads(read(TREES/"main590-tree-index.json","53167bbbc2d43e428a63000158c1f16fe131c651c1f9d874d1d19ef47fe6bd8e"))
pt = json.loads(read(TREES/"proofcf54-tree.json","0064f1346e3d183f474805f953961ad4d4750c7cef2d492edbe17bbb94b5cd17"))
prior_materialized = json.loads(read(PRIOR/"materialized-files.json"))
producer_rows = {r["path"]:r for r in prior_materialized["files"]}
request = {"producer":{"controller_commit":report["controller_commit"],"run_id":report["hosted_run"],"attempt":report["attempt"]},
           "admission":{"sha256":sha(admission_raw)}}
assert request["producer"]=={"controller_commit":"54980114c20a427bb8938b4cfd0ff940f9c6811e","run_id":48629908147,"attempt":1}
ns0={"__name__":"ea06_selection_fixture","__file__":str(ROOT/"hosted_wrapper.py")}
exec(compile(source.decode(),str(ROOT/"hosted_wrapper.py"),"exec"),ns0)
expected = {r["path"]:dict(r) for r in baseline["rows"]}
assert len(expected)==baseline["file_count"]==5436
for p,row in expected.items():
    assert mt[p]["mode"]==row["mode"] and mt[p]["git_blob"]==row["git_blob"] and mt[p]["type"]=="blob"
for p,(git_blob,digest,size) in ns0["COUNT_DOCS"].items():
    assert mt[p]["git_blob"]==git_blob and mt[p]["mode"]=="100644"
    row={"path":p,"mode":"100644","git_blob":git_blob,"sha256":digest,"bytes":size}
    assert p not in expected
    expected[p]=row
for p in ns0["OWNED"]+(ns0["CONTRIBUTION"],):
    assert p not in expected
    expected[p]={"path":p,"mode":pt[p]["mode"],"git_blob":pt[p]["git_blob"]}
for p in ns0["CONTROLLERS"]:
    assert p not in expected
    expected[p]={k:producer_rows[p][k] for k in ("path","mode","git_blob")}
assert len(expected)==5455
missing=sorted(set(pins)-set(expected))
assert len(pins)==2953 and len(missing)==1634
missing_sha=sha(("\n".join(missing)+"\n").encode())
assert missing_sha=="481c742d1f1778b7500550a4e24d595a5c60ea622969681952a866b1dbb43a85"
for p in missing:
    assert mt[p]==pt[p] and mt[p]["git_blob"]==pins[p]["git_blob"]
    expected[p]={"path":p,"mode":mt[p]["mode"],"git_blob":mt[p]["git_blob"]}
assert len(expected)==7089 and not set(expected)&set(evidence)

class Selected(Exception):
    def __init__(self, rows):
        self.rows=rows

def select(mutation=None,bad_report=False,reduced_report_cap=False):
    ns={"__name__":"ea06_selection_fixture","__file__":str(ROOT/"hosted_wrapper.py")}
    exec(compile(source.decode(),str(ROOT/"hosted_wrapper.py"),"exec"),ns)
    main_tree,proof_tree=copy.deepcopy(mt),copy.deepcopy(pt)
    if mutation:
        mutation(main_tree,proof_tree)
    def fake_tree(store,revision):
        if revision==MAIN:
            return main_tree
        if revision==PROOF:
            return proof_tree
        assert revision==request["producer"]["controller_commit"]
        return {p:{"type":"blob","mode":producer_rows[p]["mode"],"git_blob":producer_rows[p]["git_blob"]} for p in ns["CONTROLLERS"]}
    def fake_git(store,*args,data=None,network=False):
        if args[0]=="rev-parse":
            assert args[1]==MAIN+"^{tree}"
            return (ns["BASELINE_TREE"]+"\n").encode()
        if "fetch" in args and "--stdin" in args:
            rows=copy.deepcopy(inspect.currentframe().f_back.f_locals["selected"])
            assert data.decode().splitlines()==sorted({r["git_blob"] for r in rows.values()})
            raise Selected(rows)
        assert args[0] in ("remote","config","fetch"),args
        return b""
    def fake_bounded(path):
        if path==ROOT/"inputs/baseline-inputs.json":
            return baseline_raw
        assert path==ROOT/"inputs/admission.json"
        return admission_raw
    def fake_init(*args,**kwargs):
        assert args[0][:3]==["git","init","--bare"]
        return types.SimpleNamespace(returncode=0)
    ns["tree"]=fake_tree
    ns["git"]=fake_git
    ns["bounded"]=fake_bounded
    ns["subprocess"]=types.SimpleNamespace(run=fake_init,PIPE=-1)
    if reduced_report_cap:
        ns["MAX_BLOB"]=10_000_000
    ev=dict(evidence)
    if bad_report:
        ev[REPORT]=bytes([ev[REPORT][0]^1])+ev[REPORT][1:]
    try:
        ns["materialize"](ROOT,request,ev)
    except Selected as chosen:
        return chosen.rows
    raise AssertionError("Selection unexpectedly returned")

checks=[]
actual=select()
assert actual==expected and len(actual)+len(evidence)==7095
checks.append({"name":"complete_actual5436_baseline2953_proof_union7089_sources_plus6_evidence","passed":True})
first=missing[0]
def missing_path(mt,pt):
    del mt[first]
def wrong_mode(mt,pt):
    mt[first]["mode"]="100755" if mt[first]["mode"]=="100644" else "100644"
def wrong_oid(mt,pt):
    mt[first]["git_blob"]="0"*40
for name,mutation in (("missing_current_path",missing_path),("current_proof_mode_mismatch",wrong_mode),("current_proof_oid_mismatch",wrong_oid)):
    try:
        select(mutation=mutation)
    except RuntimeError as e:
        assert "Missing proof input changed on current main" in str(e)
        checks.append({"name":name,"passed":True,"rejected":str(e)})
    else:
        raise AssertionError(name+" did not reject")
for name,kwargs,wanted in (("changed_admitted_report_bytes",{"bad_report":True},"Admitted report bytes differ"),
                           ("bounded_report_decompression",{"reduced_report_cap":True},"Admitted report exceeds bound")):
    try:
        select(**kwargs)
    except RuntimeError as e:
        assert wanted in str(e)
        checks.append({"name":name,"passed":True,"rejected":str(e)})
    else:
        raise AssertionError(name+" did not reject")

pns={"__name__":"ea06_counter_fixture","__file__":str(ROOT/"preparer.py")}
exec(compile(preparer.decode(),str(ROOT/"preparer.py"),"exec"),pns)
audit_raw=read(Path("/home/agent/ea06_claims_review/current590/complete-source-audit.json"),"4c69cd1001d7a94a2e32cc2bc0a221ed247096354aa9fd8f66887187f393c014")
audit=json.loads(audit_raw)
assert pns["BEFORE_COUNTS"]==audit["statusCounts"]=={"proved":606,"open":72,"conditional":0}
counter=baseline_report["original_contract"]["status_counts"]
assert counter=={"proved":606,"open":72}
func=next(x for x in ast.parse(preparer).body if isinstance(x,ast.FunctionDef) and x.name=="prepare_values")
guard=next(x.value for x in func.body if isinstance(x,ast.Expr) and isinstance(x.value,ast.Call)
           and len(x.value.args)>1 and isinstance(x.value.args[1],ast.Constant)
           and x.value.args[1].value=="Current peer status counts differ")
expr=compile(ast.fix_missing_locations(ast.Expression(guard.args[0])),"actual-count-guard","eval")
# This representation fixture reconstructs only the actual report's status multiset.
status_nodes={str(i):{"status":s} for i,s in enumerate(s for s,n in counter.items() for _ in range(n))}
assert eval(expr,pns,{"old_nodes":status_nodes}) is True
status_nodes["unexpected"]={"status":"partial"}
assert eval(expr,pns,{"old_nodes":status_nodes}) is False
assert counter!=pns["BEFORE_COUNTS"]
checks.append({"name":"actual_zero_status_representations_reconcile_and_extra_status_rejects","passed":True})
assert len(checks)==7
for path,digest in seen.items():
    assert sha(Path(path).read_bytes())==digest
receipt={"schema":"ea06-candidate-actual590-input-selection-checks/v1","result":"all-seven-actual-input-checks-passed",
         "wrapper_sha256":WRAPPER_SHA,"preparer_sha256":PREPARER_SHA,"harness_sha256":sha(Path(__file__).read_bytes()),
         "main_commit":MAIN,"proof_commit":PROOF,"baseline_run":48653606630,
         "baseline_inputs_sha256":sha(baseline_raw),"admission_sha256":sha(admission_raw),
         "accepted_report_sha256":sha(report_raw),"counts":{"baseline_rows":5436,"pre_missing_rows":5455,
             "pinned_proof_rows":2953,"missing_lean_rows":1634,"source_rows":7089,"evidence_rows":6,"total_rows":7095},
         "missing_newline_list_sha256":missing_sha,"checks":checks,"input_files_sha256":seen,"input_boundary_stable":True,
         "scope":"Executed exact current materialize selection code against actual590 inventory, actual accepted report/admission/evidence and immutable current/proof/producer metadata. Network/subprocess/input-read plumbing is supplied from those exact records; the check stops before the first body fetch. The seventh check evaluates the exact preparer AST count guard on the actual baseline-report status multiset and the complete actual audit status map. No full materialization, renderer, Lean, candidate acceptance or ref operation is claimed.",
         "source_body_fetches":0,"candidate_file_writes":0,"renderer_runs":0}
out=ROOT/"actual-input-selection-checks.json"
out.write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps({"receipt":str(out),"sha256":sha(out.read_bytes()),"bytes":out.stat().st_size,
                  "harness_sha256":receipt["harness_sha256"],"checks":len(checks),"result":receipt["result"]},indent=2))
