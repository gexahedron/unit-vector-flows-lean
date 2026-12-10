import hashlib,json,zipfile,resource,collections
from pathlib import Path
from stream_json_tables import select_nested_tables,select_table
resource.setrlimit(resource.RLIMIT_AS,(512*1024*1024,512*1024*1024))
O=Path("/tmp/jain-0d075/claims-review");F=Path("/tmp/jain-0d075/future60")
COMPILER="db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SUFFIX=(".olean.private",".olean.server",".ir.sig",".olean",".ilean",".ir")
def need(v,msg):
    if not v:raise ValueError(msg)
def digest(p):
    h=hashlib.sha256()
    with Path(p).open("rb") as f:
        for b in iter(lambda:f.read(1048576),b""):h.update(b)
    return h.hexdigest()
def sha(b):return hashlib.sha256(b).hexdigest()
def canonical(j):return (json.dumps(j,indent=2,sort_keys=True)+"\n").encode()
pins={"regularity.zip":"bd3ddc66500c0f7429e1c29c294154cb04abb93e0790bc245b0fa7dcffac129a",
 "baseline.json":"95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c",
 "extension.json":"3bf880dc43994715f7fe97623a9e43a01cb5cda38462c2c5fb1115d974cad590",
 "frontier.json":"332d81b4add502ca8fd107f4a631aa0dbeb621b20815631f2b4045fb1b3f95d7"}
for path,value in pins.items():need(digest(F/path)==value,"input identity "+path)
need((F/"regularity.zip").stat().st_size==32855829,"ZIP bytes")
S=json.loads((O/"future60-original-inventory-selection.json").read_text())
need(digest(O/"future60-original-inventory-selection.json")=="bee90923101d002538d563728348ec176bc6450883b9447be797eb81585a5b61","own historical selection")
front=json.loads((F/"frontier.json").read_text());ext=json.loads((F/"extension.json").read_text())
need(set(S["modules"])==set(front["additional_sources"]) and len(S["modules"])==60,"module scope")
config=ext["configurations"]
rows={};union={};memory=collections.Counter();warnings=collections.Counter();all_outputs={};logsizes=collections.Counter()
def normalize(p):
    if p.endswith(".lean"):
        if "/.lake/packages/" in p:
            rest=p.split("/.lake/packages/",1)[1].split("/",1)[1]
            return "source:"+rest[:-5].replace("/",".")
        if "/JainFirst/" in p:return "source:JainFirst."+p.split("/JainFirst/",1)[1][:-5].replace("/",".")
        raise ValueError("unknown source path "+p)
    if "/lib/lean/" in p:
        rest=p.split("/lib/lean/",1)[1]
        for suffix in SUFFIX:
            if rest.endswith(suffix):return "artifact:"+rest[:-len(suffix)].replace("/",".")+":"+suffix
        raise ValueError("unknown artifact path "+p)
    if Path(p).name in config:return "config:"+Path(p).name
    raise ValueError("unknown input "+p)
with zipfile.ZipFile(F/"regularity.zip") as z:
    names=z.namelist();manifest_raw=z.read("manifest.json")
    need(sha(manifest_raw)=="61702f806b56178f3d6cda36e7387cfaa09b8717c1715d3325b5fec3c6dc4eda","original manifest")
    manifest=json.loads(manifest_raw)
    need(str(manifest["run_id"])=="47754854023" and manifest["compiler_sha256"]==COMPILER,"original manifest origin")
    for m,old in S["modules"].items():
        rp="receipts/"+m+".json";lp="logs/"+m+".log"
        need(names.count(rp)==1 and names.count(lp)==1,"ambiguous original member")
        rb=z.read(rp);lb=z.read(lp)
        need({"sha256":sha(rb),"bytes":len(rb)}==old["receipt_identity"]==manifest["files"][rp],"receipt identity")
        need({"sha256":sha(lb),"bytes":len(lb)}==old["log_identity"]==manifest["files"][lp],"log identity")
        r=json.loads(rb);need(r["module"]==m and r["exit_code"]==0 and r["stable"] is True and r["all_six_artifacts"] is True,"receipt success")
        need(r["source_and_imports_before"]==r["source_and_imports_after"]==old["original_inputs"],"old input stability")
        need(r["compilerDistribution"]["lean_binary_sha256"]==COMPILER and r["compilerDistribution"]["release"]=="v4.36.0","compiler release")
        need(r["packageOptions"]==[] and r["packageConfiguration"]=={} and r["warningAsError"] is old["warningAsError"] is False,"package recipe")
        need(r["log_sha256"]==sha(lb),"log binding")
        c=r["command"];cwd=r["cwd"];rel=m.replace(".","/")
        need(c[0].endswith("/bin/lean") and c[2] in ("-M4096","-M10000") and
         c==[c[0],"-j1",c[2],"-o",cwd+"/.lake/build/lib/lean/"+rel+".olean",
             "-i",cwd+"/.lake/build/lib/lean/"+rel+".ilean",cwd+"/"+rel+".lean"],"exact original command")
        memory[c[2]]+=1;warnings[str(r["warningAsError"])]+=1;logsizes[len(lb)]+=1
        outputs={}
        for path,value in r["artifacts"].items():
            choices=[s for s in SUFFIX if path.endswith("/"+rel+s)]
            need(len(choices)==1 and choices[0] not in outputs,"output identity")
            outputs[choices[0]]=value
        need(outputs=={s:v["sha256"] for s,v in old["artifact_identities"].items()},"six original outputs")
        all_outputs[m]=outputs
        for p,value in r["source_and_imports_before"].items():
            k=normalize(p);need(k not in union or union[k]==value,"new input hash conflict")
            union[k]=value
        rows[m]={"receipt_sha256":sha(rb),"log_sha256":sha(lb),"source_sha256":old["source_sha256"],
         "memory_flag":c[2],"warningAsError":False,"outputs":outputs,
         "input_count":len(r["source_and_imports_before"]),"receipt_ciExecution":r.get("ciExecution")}
    extbytes=z.read("ci-bootstrap/external-artifacts.json")
    need({"sha256":sha(extbytes),"bytes":len(extbytes)}==manifest["files"]["ci-bootstrap/external-artifacts.json"],"original package inventory")
    need(digest(F/"external-artifacts.json")==sha(extbytes),"retained package inventory")
new_names={r["module"] for r in front["unresolved"]}
newext,extcount=select_table(F/"external-artifacts.json",new_names)
need(set(newext)==new_names and extcount==8290,"four original package rows")
for m,row in newext.items():need(set(row["artifacts"])==set(SUFFIX),"external six parts")
wanted={k.split(":")[1] for k in union if k.startswith(("source:","artifact:"))}|set(S["modules"])|new_names
base,basecounts=select_nested_tables(F/"baseline.json",{"selected_modules":wanted,"external_boundaries":wanted,"expected_artifacts":wanted})
need(not(set(S["modules"])&set(base["selected_modules"])) and
 not(set(S["modules"])&set(ext["additional_modules"])) and
 not(new_names&set(base["external_boundaries"])) and
 not(new_names&set(ext["additional_external_boundaries"])),"scope overlaps earlier cohort")
sources={m:r["source_sha256"] for m,r in base["selected_modules"].items()}
sources.update({m:r["source_sha256"] for m,r in base["external_boundaries"].items()})
sources.update({m:r["source_sha256"] for m,r in ext["additional_modules"].items()})
sources.update({m:r["source_sha256"] for m,r in ext["additional_external_boundaries"].items()})
sources.update({m:r["source_sha256"] for m,r in S["modules"].items()})
sources.update({m:r["source_sha256"] for m,r in newext.items()})
parts=dict(base["expected_artifacts"])
parts.update({m:r["expected_artifacts"] for m,r in ext["additional_modules"].items()})
parts.update({m:r["artifacts"] for m,r in ext["additional_external_boundaries"].items()})
parts.update(all_outputs)
parts.update({m:{s:a["sha256"] for s,a in r["artifacts"].items()} for m,r in newext.items()})
kinds=collections.Counter()
for key,value in union.items():
    cells=key.split(":");kind,name=cells[:2]
    if kind=="config":expected=config[name]
    elif kind=="source":expected=sources[name]
    elif kind=="artifact":expected=parts[name][cells[2]]
    else:raise ValueError("unknown normalized key")
    need(value==expected,"full new original input mismatch "+key);kinds[kind]+=1
union_raw=canonical(union)
(O/"future60-independent-input-union.json").write_bytes(union_raw)
report={"schema":"independent-future60-original-record-replay/v1","status":"PASS-record-closure-only",
 "original_zip_sha256":pins["regularity.zip"],"original_zip_bytes":32855829,
 "original_manifest_sha256":sha(manifest_raw),"original_producer_candidate_complete":manifest["candidate_complete"],
 "individual_original_records_selected_only":True,"historical_inventory_sha256":S["inventory_sha256"],
 "source_frontier_sha256":pins["frontier.json"],"baseline_sha256":pins["baseline.json"],
 "prior22_extension_sha256":pins["extension.json"],"compiler_sha256":COMPILER,
 "records":rows,"record_pairs":len(rows),"part_count":sum(len(x) for x in all_outputs.values()),
 "recorded_part_bytes":sum(x["bytes"] for r in S["modules"].values() for x in r["artifact_identities"].values()),
 "memory_flag_counts":dict(memory),"warningAsError_counts":dict(warnings),"log_size_counts":dict(logsizes),
 "original_external_inventory_sha256":digest(F/"external-artifacts.json"),
 "original_external_inventory_entries":extcount,"new_external_boundaries":newext,
 "normalized_original_inputs":len(union),"normalized_input_kind_counts":dict(kinds),
 "normalized_original_input_union_sha256":sha(union_raw),"normalized_original_input_union_bytes":len(union_raw),
 "all_inputs_equal_exact_existing_plus_new_families":True,"conflicts":[],
 "baseline_table_counts":basecounts,"peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
 "limits":["No actual360new project bodies or24new package bodies have been admitted by this record replay.",
 "No whole original incomplete producer candidate acceptance is inferred.",
 "Current target/package source and physical namespace/compiler qualification remains mandatory for a future consumer.",
 "No Lean, cache staging, source or ref mutation. Current14run remains a separate scope."]}
(O/"future60-independent-record-review.json").write_bytes(canonical(report))
print(json.dumps({k:v for k,v in report.items() if k not in ("records","new_external_boundaries")}))
