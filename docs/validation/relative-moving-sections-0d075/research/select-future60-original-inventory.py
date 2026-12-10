import hashlib,json,resource
from pathlib import Path
from stream_json_tables import select_nested_tables
resource.setrlimit(resource.RLIMIT_AS,(512*1024*1024,512*1024*1024))
O=Path("/tmp/jain-0d075/claims-review")
E=Path("/tmp/jain-0d075/recovery-three/extracted/evidence")
F=Path("/tmp/jain-0d075/future60/frontier.json")
def need(v,msg):
    if not v:raise ValueError(msg)
def digest(p):
    h=hashlib.sha256()
    with Path(p).open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):h.update(b)
    return h.hexdigest()
need(digest(F)=="332d81b4add502ca8fd107f4a631aa0dbeb621b20815631f2b4045fb1b3f95d7","frontier bytes")
front=json.loads(F.read_text());names=set(front["additional_sources"])
inv=E/"original/checkpoint/inventory.json"
need(digest(inv)=="5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216","historical inventory")
meta,counts=select_nested_tables(inv,{"accepted_modules":names,"files":set()})
need(counts=={"accepted_modules":3202,"files":26629},"original table counts")
selected=meta["accepted_modules"]
missing=sorted(names-set(selected));wanted=set();source_mismatches=[];import_mismatches=[];rows={}
suffixes=(".olean.private",".olean.server",".ir.sig",".olean",".ilean",".ir")
def source_module(path):
    if "/.lake/packages/" in path:
        return path.split("/.lake/packages/",1)[1].split("/",1)[1][:-5].replace("/",".")
    if "/JainFirst/" in path:return "JainFirst."+path.split("/JainFirst/",1)[1][:-5].replace("/",".")
    raise ValueError("Unknown original source path "+path)
for m,row in selected.items():
    current=front["additional_sources"][m];rel=m.replace(".","/")
    own=[(p,v) for p,v in row["source_and_imports"].items() if p.endswith("/"+rel+".lean")]
    if len(own)!=1 or own[0][1]!=current["source_sha256"]:source_mismatches.append(m)
    recorded={source_module(p) for p in row["source_and_imports"] if p.endswith(".lean")}
    expected={m}|{r["module"] for r in current["imports"] if not r["module"].startswith(("Init","Lean"))}
    if recorded!=expected:import_mismatches.append({"module":m,"missing":sorted(expected-recorded),"extra":sorted(recorded-expected)})
    receipt=row["receipt"];log="build/logs/"+m+".log";stem="unit-vector-flows-lean/.lake/build/lib/lean/"+rel
    wanted|={receipt,log}|{stem+s for s in suffixes}
    rows[m]={"source_git_blob":current["git_blob"],"source_sha256":current["source_sha256"],
     "receipt_member":receipt,"log_member":log,"artifact_member_stem":stem,
     "warningAsError":row["warningAsError"],"original_inputs":row["source_and_imports"],
     "direct_imports":sorted(expected-{m})}
files,counts2=select_nested_tables(inv,{"accepted_modules":set(),"files":wanted})
absent_files=sorted(wanted-set(files["files"]))
for m,row in rows.items():
    row["receipt_identity"]=files["files"].get(row["receipt_member"])
    row["log_identity"]=files["files"].get(row["log_member"])
    row["artifact_identities"]={s:files["files"].get(row["artifact_member_stem"]+s) for s in suffixes}
out={"schema":"independent-future60-original-checkpoint-selection/v1",
 "status":"record-projection-only; raw receipts and actual output bodies not admitted",
 "inventory_sha256":digest(inv),"original_table_counts":counts,
 "frontier_sha256":digest(F),"requested_modules":len(names),"present_modules":len(selected),
 "selected_member_count":len(files["files"]),"requested_member_count":len(wanted),
 "missing_modules":missing,"missing_members":absent_files,"source_mismatches":source_mismatches,
 "header_import_set_mismatches":import_mismatches,"modules":rows,
 "peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
 "limits":["Original successful command/compiler/outputs must still be read from the exact raw receipt.",
 "Output digests in this inventory are not proof that those bodies are present in the current namespace."]}
(O/"future60-original-inventory-selection.json").write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
print(json.dumps({k:v for k,v in out.items() if k!="modules"}))
