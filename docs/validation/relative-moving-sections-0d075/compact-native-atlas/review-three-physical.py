import hashlib,json,gzip,tarfile,zipfile,resource
from pathlib import Path,PurePosixPath
resource.setrlimit(resource.RLIMIT_AS,(512*1024*1024,512*1024*1024))
ROOT=Path("/tmp/jain-0d075/recovery-three")
OUT=Path("/tmp/jain-0d075/claims-review")
E=ROOT/"extracted/evidence"
I=json.loads((OUT/"three-review-inputs.json").read_text())
P=I["provider"]; S=I["spec"]
def need(v,msg):
    if not v: raise ValueError(msg)
def hs(path):
    h=hashlib.sha256(); n=0
    with Path(path).open("rb") as f:
        for b in iter(lambda:f.read(1024*1024),b""):h.update(b);n+=len(b)
    return {"sha256":h.hexdigest(),"bytes":n}
def stream(f):
    h=hashlib.sha256();n=0
    for b in iter(lambda:f.read(1024*1024),b""):h.update(b);n+=len(b)
    return {"sha256":h.hexdigest(),"bytes":n}
def gitsha(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
zid=hs(ROOT/"provider.zip")
need(zid=={"sha256":P["zip_sha256"],"bytes":P["bytes"]},"provider ZIP mismatch")
provider=json.loads((ROOT/"provider.json").read_text())
need(provider["id"]==P["artifact"] and provider["workflow_run"]["id"]==P["run"] and
 provider["workflow_run"]["head_sha"]==P["helper"] and provider["digest"]=="sha256:"+P["zip_sha256"] and
 provider["size_in_bytes"]==P["bytes"] and provider["expired"] is False,"provider metadata")
with zipfile.ZipFile(ROOT/"provider.zip") as z:
    need(sorted(z.namelist())==["evidence.sha256","evidence.tar.gz"] and len(z.infolist())==2,"ZIP members")
    need(z.read("evidence.sha256").decode().split()[0]==P["tar_sha256"],"producer checksum")
    with z.open("evidence.tar.gz") as f:inner=stream(f)
need(inner["sha256"]==P["tar_sha256"] and hs(ROOT/"evidence.tar.gz")==inner,"inner gzip")
with gzip.open(ROOT/"evidence.tar.gz","rb") as f:raw=stream(f)
need(raw=={"sha256":P["raw_tar_sha256"],"bytes":P["raw_tar_bytes"]} and hs(ROOT/"evidence.tar")==raw,"complete TAR/footer")
members={}
with tarfile.open(ROOT/"evidence.tar","r:") as t:
    for m in t:
        q=PurePosixPath(m.name)
        need(m.isfile() and not q.is_absolute() and ".." not in q.parts and q.parts[0]=="evidence","unsafe TAR")
        name=q.relative_to("evidence").as_posix()
        need(name not in members,"duplicate TAR")
        with t.extractfile(m) as f:r=stream(f)
        need(r["bytes"]==m.size,"truncated TAR")
        members[name]=r
need(len(members)==P["members"],"member count")
need(members["member-inventory.json"]["sha256"]==P["index_sha256"],"member index pin")
index=json.loads((E/"member-inventory.json").read_text())
need(hs(E/"member-inventory.json")==members["member-inventory.json"],"local index bytes")
need(index["files"]=={k:v for k,v in members.items() if k!="member-inventory.json"},"complete member identities")
for path,digest in [("transfer-spec.json", "42424d93eb65fecc507c1300c584f4090e8bbd66290af6fc426c67f104700ee1"),
 ("exact-baseline-requirements.json",S["baseline_sha256"]),
 ("original/checkpoint/inventory.json",S["checkpoint"]["inventory_sha256"]),
 ("executed-helper/extract.py",I["expected_helper_sha256"]),
 ("executed-helper/transport.py",I["expected_transport_sha256"]),
 ("executed-helper/stream_json_tables.py",I["expected_reader_sha256"])]:
    need(members[path]["sha256"]==digest and hs(E/path)==members[path],"fixed original/code bytes "+path)
parts={}; receipts={}; inputs={}; normalized={}; maps={}
MEMORY={"JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientOperator":"-M4096","JainFirst.Pairwise.NativeSelectedContinuationZeroChartsPhysicalReadout":"-M10000","JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeFactor":"-M4096"}
SUFFIX=(".olean.private",".olean.server",".ir.sig",".olean",".ilean",".ir")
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
        raise ValueError("unknown artifact "+p)
    if Path(p).name in S["configurations"]:return "config:"+Path(p).name
    raise ValueError("unknown input "+p)
for member,expected in S["selected_checkpoint_members"].items():
    name="original/checkpoint/subset/"+member
    need(members[name]==expected and hs(E/name)==expected,"selected original bytes "+member)
    if "/.lake/build/lib/lean/" in member:parts[name]=expected
need(len(parts)==18,"18 bodies")
for module,row in S["modules"].items():
    prior=I["prior_three"][module]
    need(row["source_sha256"]==prior["source_sha256"] and row["receipt"]["sha256"]==prior["receipt_sha256"] and
     row["log"]["sha256"]==prior["log_sha256"] and row["expected_artifacts"]==prior["six_output_hashes"],"prior independent record mismatch")
    rpath=E/"original/checkpoint/subset"/row["receipt"]["checkpoint_member"]
    r=json.loads(rpath.read_text())
    need(r["module"]==module and r["exit_code"]==0 and r["stable"] is True and r["all_six_artifacts"] is True,"receipt status")
    need(r["source_and_imports_before"]==r["source_and_imports_after"],"receipt instability")
    need(r["compilerDistribution"]=={"release":"v4.36.0","lean_binary_sha256":S["compiler_sha256"]},"compiler")
    need(r["packageOptions"]==[] and r["packageConfiguration"]=={} and r["warningAsError"] is prior["warningAsError"],"recipe")
    need(r["log_sha256"]==row["log"]["sha256"],"log")
    cmd=r["command"]; cwd=r["cwd"]; rel=module.replace(".","/")
    need(cmd==[cmd[0],"-j1",MEMORY[module],"-o",cwd+"/.lake/build/lib/lean/"+rel+".olean","-i",
     cwd+"/.lake/build/lib/lean/"+rel+".ilean",cwd+"/"+rel+".lean"] and cmd[0].endswith("/bin/lean"),"original exact command")
    outputs={}
    for path,value in r["artifacts"].items():
        matches=[s for s in SUFFIX if path.endswith("/"+rel+s)]
        need(len(matches)==1 and matches[0] not in outputs,"output suffix")
        outputs[matches[0]]=value
    need(outputs==row["expected_artifacts"],"output records")
    source=E/"proof-source"/(rel+".lean"); data=source.read_bytes()
    need(hashlib.sha256(data).hexdigest()==row["source_sha256"] and gitsha(data)==row["source_git_blob"],"current source snapshot")
    for p,checksum in r["source_and_imports_before"].items():
        k=normalize(p);need(k not in normalized or normalized[k]==checksum,"input conflict")
        normalized[k]=checksum;inputs[p]=checksum
    receipts[module]={"receipt_sha256":row["receipt"]["sha256"],"source_sha256":row["source_sha256"],"outputs":outputs,
      "input_entries":len(r["source_and_imports_before"]),"command":cmd,"warningAsError":r["warningAsError"],"ciExecution":r.get("ciExecution")}
need(len(normalized)==S["expected_original_input_union_count"]==117,"input union count")
for p,sha in S["configurations"].items():need(hs(E/"proof-source"/p)["sha256"]==sha,"config snapshot")
status=json.loads((E/"status.json").read_text())
need(status["status"]=="selected-original-families-physically-authenticated" and status["failure"] is None and
 status["compiler_invoked"] is False and status["cache_installed"] is False and status["git_writes"] is False and
 status["source_commit"]==S["source_commit"] and status["producer"]["GITHUB_SHA"]==P["helper"] and
 status["producer"]["GITHUB_RUN_ID"]==str(P["run"]),"extractor execution status")
report={"status":"physical-packet-and-original-record-PASS","provider":P,"outer_zip":zid,"inner_gzip":inner,"complete_raw_tar":raw,
 "complete_gzip_footer":True,"members":members,"receipt_records":receipts,"output_parts":len(parts),
 "output_bytes":sum(x["bytes"] for x in parts.values()),"normalized_original_inputs":normalized,
 "scope":"Original-byte transport and exact prior-record binding only. Current consumer sources/compiler/packages/namespace still require runtime qualification.",
 "compiler_invoked":False,"peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
(OUT/"three-independent-physical-stage.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print(json.dumps({"phase":"physical-and-receipt-pass","members":len(members),"parts":len(parts),"part_bytes":sum(x["bytes"] for x in parts.values()),"inputs":len(normalized),"peak_rss_kib":report["peak_rss_kib"]}))
