#!/usr/bin/env python3
"""Independent raw evidence integrity checker; mathematical acceptance is separate."""
import argparse, ast, hashlib, json, re, shutil, stat, tarfile, zipfile
from collections import Counter
from pathlib import Path, PurePosixPath

REPO = "gexahedron/unit-vector-flows-lean"
PROOF = "8aae6fe5829cafb925b5882268572ce5dbfa2054"
CONTROL = "70c38f7dd2f777c20e6fa2e0d8997a7a6ff9406e"
RUN = 48451753075
WORKFLOW = ".github/workflows/continuation-local-fullness-check-4f58.yml"
BRANCH = "work/continuation-local-fullness-validation-4f58"
PREFIX = "JainFirst.Unconditional.ContinuationLocalFullness."
OWNED = sorted(PREFIX + x for x in ["FixedParameter","RealCoordinate","Curve","NativeTopology","NativeRecovery","Recovery","Paper","Audit"])
IVT = "JainFirst.Analysis.NativeCurveLocalFullness"
PARTS = [".olean",".olean.private",".olean.server",".ilean",".ir",".ir.sig"]
CONTROL_HASHES = {
 "tools/lean/continuation_local_fullness_hosted_4f58.py":"410504006bfdbf20cc59f1ad6a297f08404bb9883defee403328a997be1e630c",
 WORKFLOW:"32568c3a0848f518f9edd79cc2a32baec59ae9d5c976ba63ff8a741b919b0b5e",
 "tools/lean/continuation_local_fullness_cache_4f58.py":"223c873c82978c5f4877b138aefe671a65dc428a51ee3c4448275fd7d87ad416"}
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
DONOR = "8dff0128950400292d98f16e584be93e058ac31e"
DONOR_RUN = 48169698680
DONOR_ARTIFACT = 16223281123
DONOR_ZIP = "c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
DONOR_TAR = "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
RUNTIME = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
ABI = "46bc52e7df9951794fac271d46a5013a"
OLD_GRAPH = "a9c43416fa036ba8f5d2f8f51ddeeb7f100375cada3c2f74f860aebd8eca1b86"
OLD_BORROWED = "2be7bdf6f1bcdc70d51e4115d10b208e06a82afc8b8d07a717f4c929761d0f13"

def need(ok, message):
 if not ok: raise ValueError(message)
def sha(path):
 with Path(path).open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def unique_pairs(items):
 result={}
 for key,value in items:
  need(key not in result,"Duplicate JSON key: "+key); result[key]=value
 return result
def invalid_constant(value): raise ValueError("Nonfinite JSON: "+value)
def js(raw): return json.loads(raw,object_pairs_hook=unique_pairs,parse_constant=invalid_constant)
def read(path): return js(Path(path).read_text())
def write(path,value): Path(path).write_text(json.dumps(value,sort_keys=True,indent=2)+"\n")
def stem(m): return m.replace(".","/")
def safe(name):
 p=PurePosixPath(name)
 need(p.parts and not p.is_absolute() and ".." not in p.parts and "\\" not in name and p.as_posix()==name,"Unsafe member")
 return p
def const(path,key):
 for n in ast.parse(path.read_text()).body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==key:
   return ast.literal_eval(n.value)
 raise ValueError("Missing reviewed constant")

def providers(run, artifact, zip_path, partial):
 for k,v in {"id":RUN,"run_attempt":1,"head_sha":CONTROL,"head_branch":BRANCH,"path":WORKFLOW,"event":"push","status":"completed"}.items():
  need(run.get(k)==v,"Wrong hosted producer "+k)
 need(all(run.get(k,{}).get("full_name")==REPO for k in ["repository","head_repository"]),"Wrong repository")
 need(partial or run.get("conclusion")=="success","Hosted job unsuccessful")
 need(artifact.get("name")==f"continuation-local-fullness-raw-4f58-{RUN}-1" and artifact.get("expired") is False,"Wrong artifact")
 need(artifact.get("workflow_run",{}).get("id")==RUN and artifact["workflow_run"].get("head_sha")==CONTROL,"Wrong artifact producer")
 need(artifact.get("digest")=="sha256:"+sha(zip_path) and artifact["size_in_bytes"]==zip_path.stat().st_size,"Outer bytes differ")

def extract(zip_path,dest):
 dest.mkdir(parents=True,exist_ok=False)
 outer=dest/"outer"; outer.mkdir()
 with zipfile.ZipFile(zip_path) as z:
  rows=z.infolist(); names=[r.filename for r in rows]
  need(len(names)==len(set(names)) and sum(r.file_size for r in rows)<=1024**3,"ZIP inventory")
  for r in rows:
   rel=safe(r.filename)
   need(not r.is_dir() and not r.flag_bits&1 and stat.S_IFMT(r.external_attr>>16) in (0,stat.S_IFREG),"ZIP nonregular")
   target=outer.joinpath(*rel.parts); target.parent.mkdir(parents=True,exist_ok=True)
   with z.open(r) as source,target.open("xb") as out: shutil.copyfileobj(source,out,1024*1024)
 packet=outer/"packet"; archive=packet/"evidence.tar.gz"
 need((packet/"evidence.sha256").read_text().split()==[sha(archive),"evidence.tar.gz"],"Inner digest")
 ev=dest/"evidence"; ev.mkdir()
 with tarfile.open(archive,"r:gz") as t:
  rows=t.getmembers(); names=[r.name for r in rows]
  need(len(names)==len(set(names)) and all(r.isfile() for r in rows) and sum(r.size for r in rows)<=385*1024**2,"Tar inventory")
  member=t.getmember("manifest.json"); need(member.size<=1024**2,"Manifest size")
  manifest=js(t.extractfile(member).read())
  need(manifest==read(packet/"manifest.json") and set(names)==set(manifest["files"])|{"manifest.json"},"Manifest inventory")
  for r in rows:
   target=ev.joinpath(*safe(r.name).parts); target.parent.mkdir(parents=True,exist_ok=True)
   with t.extractfile(r) as source,target.open("xb") as out: shutil.copyfileobj(source,out,1024*1024)
   if r.name!="manifest.json":
    expected=manifest["files"][r.name]
    need(target.stat().st_size==expected["bytes"] and sha(target)==expected["sha256"],"Member changed "+r.name)
 need(sum(r["bytes"] for r in manifest["files"].values())==manifest["uncompressed_bytes"],"Uncompressed total")
 for p in outer.iterdir():
  q=ev/"control"/p.name
  if p.is_file() and q.is_file(): need(sha(p)==sha(q),"Duplicate outer control differs")
 write(dest/"extraction-receipt.json",{"zip_sha256":sha(zip_path),"inner_sha256":sha(archive),"manifest_sha256":sha(ev/"manifest.json"),"members":len(manifest["files"]),"acceptance":"authenticated raw bytes only"})
 return ev,manifest

def fresh(ev,label,roots,audits,pins):
 d=ev/label; plan=read(d/"plan.json"); results=read(d/"strict-results.json"); inherited=read(d/"strict-inherited.json")
 need(plan["source_commit"]==PROOF and plan["roots"]==roots and plan["audits"]==audits and plan["whole_project"] is False,"Plan scope")
 need(plan["source_sha256"]=={m:pins[stem(m)+".lean"] for m in roots},"Plan sources")
 rows=results["records"]
 need(len(rows)==len(roots) and sorted(r["module"] for r in rows)==roots and results["audits"]==audits,"Receipt scope")
 need(inherited["owned_roots"]==roots and inherited["inputs_stable"] is True,"Inherited boundary")
 inv=read(d/"invocation.json"); cmd=inv["command"]
 need(inv["exit_code"]==0 and sha(d/"logs/fresh-driver.log")==inv["log_sha256"],"Common driver receipt")
 need(cmd[:2]==["lake","env"] and "_strict" in cmd and "--memory-mib" in cmd and cmd[cmd.index("--memory-mib")+1]=="12000" and any(x.endswith("/tools/lean/ci.py") for x in cmd),"Common invocation")
 outputs={}
 for r in rows:
  m=r["module"]
  need(r["status"]=="passed" and r["exit_code"]==0 and r["inputs_stable"] is True and r["compiler_sha256"]==COMPILER and r["source_sha256"]==plan["source_sha256"][m],"Failed/changed root "+m)
  need(all(x in r["compiler_command"] for x in ["-DwarningAsError=true","-j1","-M12000"]),"Compiler flags")
  need(set(r["outputs_sha256"])=={"strict/"+stem(m)+s for s in PARTS},"Six facets required")
  for rel,h in r["outputs_sha256"].items():
   need(sha(d/rel)==h,"Output hash changed"); outputs[rel]=h
  need(sha(d/"logs"/(m+".log"))==r["log_sha256"],"Compiler log changed")
 need({p.relative_to(d).as_posix() for p in (d/"strict").rglob("*") if p.is_file()}==set(outputs),"Extra/missing archived facets")
 active=read(ev/"control/active-run.json"); remote=active["run" if label=="run" else "ivt_run"]
 known={p:r["sha256"] for p,r in inherited["borrowed"].items()}
 known.update({remote+"/"+p:h for p,h in outputs.items()})
 for row in rows:
  for p,h in row["imports_sha256"].items():
   if "/JainFirst/" in p: need(known.get(p)==h,"Imported project bytes are not bound to exact inherited/fresh outputs")
 return {"plan":plan,"records":rows,"inherited":inherited,"outputs":outputs}

def normalized(row):
 result={}
 for p,h in row["source_inputs"].items():
  marker=next((x for x in ["/.lake/packages/","/JainFirst/","/src/lean/"] if x in p),None)
  rel=marker[1:]+p.split(marker,1)[1] if marker else "JainFirst.lean" if p.endswith("/JainFirst.lean") else None
  need(rel is not None and rel not in result,"Unknown/duplicate source input"); result[rel]=h
 return result
def inherited_relative(row):
 marker="/.lake/build/lib/lean/"
 need(marker in row["source"],"Unexpected inherited source")
 return row["source"].split(marker,1)[1]

def native(ev,own,ivt,old):
 gp=old/"control/source-graph.json"; bp=old/"run/strict-inherited.json"
 need(sha(gp)==OLD_GRAPH and sha(bp)==OLD_BORROWED,"Original donor metadata changed")
 original=read(gp)["modules"]; oldrows=read(bp)["borrowed"]
 record=read(ev/"control/source-graph.json"); graph=record["modules"]
 need(record["proof_commit"]==PROOF and len(graph)==3029 and not set(graph)&set(OWNED+[IVT]),"Native graph scope")
 for m,row in graph.items():
  prev=original[m]
  need(all(row[k]==prev[k] for k in ["source","source_sha256","project_imports"]) and normalized(row)==normalized(prev),"Native source mismatch "+m)
  need(set(row["project_imports"])<=set(graph),"Native graph not closed")
 lock=read(ev/"source/lake-manifest.json")
 need(record["packages"]==[{"name":r["name"],"revision":r["rev"]} for r in lock["packages"]],"Package revisions")
 hyd=read(ev/"control/native-hydration.json")
 need(hyd["exit_code"]==0 and hyd["command"]==["lake","--no-build","--rehash","--no-ansi","--wfail","build"]+["+"+m+":olean" for m in record["roots"]],"Native no-build scope")
 need(sha(ev/"control/native-hydration.log")==hyd["log_sha256"],"Hydration log")
 expected={stem(m)+s for m in graph for s in PARTS}
 oldfacets={inherited_relative(r):r["sha256"] for r in oldrows.values() if inherited_relative(r) in expected}
 need(set(oldfacets)==expected,"Original six-facet coverage")
 for run in [own,ivt]:
  rows=run["inherited"]["borrowed"]
  got={inherited_relative(r):r["sha256"] for r in rows.values() if inherited_relative(r) in expected}
  need(got==oldfacets,"Fresh run borrowed changed native artifact")
  need(not any(any(inherited_relative(r).startswith(stem(m)+".") for m in OWNED) for r in rows.values()),"Borrowed owned output")
 return {"modules":len(graph),"original_facets_verified_per_run":len(oldfacets),"source_graph_sha256":OLD_GRAPH,"inherited_reference_sha256":OLD_BORROWED}

def boundary(ev,own,ivt,pins):
 b=read(ev/"control/full-input-boundary.json"); before=read(ev/"control/runtime-before.json"); after=read(ev/"control/runtime-after.json")
 need(b["stable"] is True and b["source_before"]==b["source_after"] and b["proof_commit"]==PROOF and b["compiler_sha256"]==COMPILER,"Final source boundary")
 need(before==after and before["compiler_sha256"]==COMPILER and sha(ev/"control/runtime-before.json")==b["runtime_before_sha256"] and sha(ev/"control/runtime-after.json")==b["runtime_after_sha256"],"Runtime boundary")
 need(read(ev/"control/runtime-archive.json")=={"bytes":607649028,"sha256":RUNTIME,"verified":True},"Runtime archive")
 summary=read(ev/"run/summary.json")
 need(summary["status"]=="strict-roots-passed-review-required" and summary["exit_code"]==0 and summary["plan"]==own["plan"],"Final summary")
 identity=summary["identity"]
 need(identity["compiler_sha256"]==COMPILER and hashlib.sha256(json.dumps(identity,sort_keys=True).encode()).hexdigest()[:32]==ABI,"Compiler ABI")
 need(identity["configuration"]=={p:pins[p] for p in ["lean-toolchain","lakefile.toml","lake-manifest.json"]},"Config hashes")
 adapter=read(ev/"control/fresh-ivt-adapter.json")
 need(adapter["module"]==IVT and adapter["source_sha256"]==pins[stem(IVT)+".lean"] and len(adapter["facets"])==6,"IVT adapter scope")
 for target,row in adapter["facets"].items():
  rel="strict/"+target.split("/.lake/build/lib/lean/",1)[1]
  need(ivt["outputs"].get(rel)==row["sha256"] and row["source"].endswith("/"+rel),"IVT output changed")
  need(any(r["source"]==target and r["sha256"]==row["sha256"] for r in own["inherited"]["borrowed"].values()),"Missing owned IVT binding")
 graph=read(ev/"control/source-graph.json")["modules"]; fresh=read(ev/"control/fresh-source-inputs.json")
 need(set(fresh)==set(OWNED+[IVT]),"Fresh input scope")
 for row in list(graph.values())+list(fresh.values()):
  need(all(b["source_before"].get(p)==h for p,h in row["source_inputs"].items()),"Input absent from boundary")
 for row in graph.values():
  need([h for p,h in b["source_before"].items() if p.endswith("/"+row["source"])]==[row["source_sha256"]],"Native module source absent from boundary")
 for path,h in pins.items():
  need([v for p,v in b["source_before"].items() if p.endswith("/"+path)]==[h],"Pinned source absent from boundary")
 for m,row in fresh.items(): need(row["source_sha256"]==pins[stem(m)+".lean"],"Fresh source graph hash differs")
 return {"runtime_file_count":len(before["files"]),"source_boundary_count":len(b["source_before"]),"final_boundary_sha256":sha(ev/"control/full-input-boundary.json"),"runtime_inventory_sha256":sha(ev/"control/runtime-before.json")}

def provenance(ev,pins):
 r=read(ev/"control/runner-provenance.json")
 need(r["proof_commit"]==PROOF and r["controller_commit"]==CONTROL and r["controller_files"]==CONTROL_HASHES and r["pinned_sources"]==pins and r["owned_roots"]==OWNED and r["fresh_prerequisite"]==IVT and r["memory_mib"]==12000 and r["jobs"]==1 and r["cold_inherited_project_compilation_permitted"] is False,"Runner provenance")
 need(r["workflow"]=={"GITHUB_REPOSITORY":REPO,"GITHUB_SHA":CONTROL,"GITHUB_WORKFLOW_SHA":CONTROL,"GITHUB_RUN_ID":str(RUN),"GITHUB_RUN_ATTEMPT":"1","GITHUB_EVENT_NAME":"push"},"Workflow identity")
 donor=read(ev/"control/producer-run.json"); a=read(ev/"control/producer-artifact.json")
 need(donor["id"]==DONOR_RUN and donor["head_sha"]==DONOR and donor["run_attempt"]==1 and donor["status"]=="completed" and donor["conclusion"]=="success","Donor run")
 need(a["id"]==DONOR_ARTIFACT and a["digest"]=="sha256:"+DONOR_ZIP and a["size_in_bytes"]==3599096777 and a["workflow_run"]["id"]==DONOR_RUN and a["workflow_run"]["head_sha"]==DONOR,"Donor artifact")
 r=read(ev/"control/restore-receipt.json")
 need(r["status"]=="restored" and r["donor_source"]==DONOR and r["donor_run"]==DONOR_RUN and r["artifact"]==DONOR_ARTIFACT and r["outer_sha256"]==DONOR_ZIP and r["inner_sha256"]==DONOR_TAR,"Restore identity")
 for p,k in [("checkpoint.json","checkpoint_sha256"),("restore.log","restore_log_sha256"),("restore-command.json","restore_command_sha256")]: need(sha(ev/"control"/p)==r[k],"Restore hash")
 marker=read(ev/"control/checkpoint.json")
 need(marker["source_commit"]==DONOR and len(marker["files_sha256"])==101476 and marker["identity"]==read(ev/"run/summary.json")["identity"],"Checkpoint marker")

def audit(ev,dest):
 p=ev/"run/logs"/(PREFIX+"Audit.log"); groups={x:[] for x in ["PUBLIC","CONTRACT","AXIOMS","ORIGIN"]}
 for line in p.read_text().splitlines():
  m=re.search(r"CONTINUATION_LOCAL_FULLNESS_(PUBLIC|CONTRACT|AXIOMS|ORIGIN) (\{.*\})$",line)
  if m: groups[m[1]].append(js(m[2]))
  elif "CONTINUATION_LOCAL_FULLNESS_" in line: raise ValueError("Malformed structured Audit record")
 src=(ev/"source"/(stem(PREFIX+"Audit")+".lean")).read_text()
 requirements=dict(re.findall(r"\("+chr(96)+r'([A-Za-z0-9_.]+), "(theorem|definition)"\)',src))
 need(len(requirements)==34 and Counter(requirements.values())=={"theorem":18,"definition":16},"Source audit inventory")
 public={r["name"]:r for r in groups["PUBLIC"]}; bodies={r["name"]:r for r in groups["CONTRACT"]}; axioms={r["name"]:r for r in groups["AXIOMS"]}; origins={r["module"]:r for r in groups["ORIGIN"]}
 need(len(public)==len(groups["PUBLIC"])==34 and {n:r["kind"] for n,r in public.items()}==requirements,"Public expression coverage")
 need(len(bodies)==len(groups["CONTRACT"])==16 and set(bodies)=={n for n,k in requirements.items() if k=="definition"},"Body expression coverage")
 need(len(axioms)==len(groups["AXIOMS"]) and set(requirements)<=set(axioms),"Actual origin coverage")
 need(len(origins)==len(groups["ORIGIN"])==7 and set(origins)==set(OWNED)-{PREFIX+"Audit"},"Implementation owner coverage")
 rendered={}
 for n,r in public.items():
  need("⋯" not in r["type"],"Truncated public type")
  rendered[n]={"module":r["module"],"kind":r["kind"],"type_sha256":hashlib.sha256(r["type"].encode()).hexdigest(),"type_fingerprint":r["type_fingerprint"]}
  if n in bodies:
   b=bodies[n]; need(b["module"]==r["module"] and "⋯" not in b["body"],"Truncated/wrong body")
   rendered[n].update(body_sha256=hashlib.sha256(b["body"].encode()).hexdigest(),body_fingerprint=b["body_fingerprint"])
 allowed={"propext","Classical.choice","Quot.sound"}
 for n,r in axioms.items():
  need(set(r["axioms"])<=allowed and r["module"] in origins and r["required_public"]==(n in requirements),"Unexpected axiom/origin")
  if n in requirements: need(r["required_kind"]==requirements[n] and r["kind"]==requirements[n] and r["module"]==public[n]["module"] and r["private"] is False,"Required kind/origin/export")
 for m,r in origins.items():
  rows=[x for x in axioms.values() if x["module"]==m]
  need(r["declarations"]==len(rows) and r["private"]==sum(x["private"] for x in rows) and r["required_public"]==sum(x["required_public"] for x in rows),"Owner totals")
  census=Counter(x["kind"] for x in rows if x["required_public"])
  need(r["required_theorems"]==census["theorem"] and r["required_definitions"]==census["definition"] and r["required_inductives"]==0 and set(r["distinct_axioms"])==set().union(*(set(x["axioms"]) for x in rows)),"Owner declaration/axiom census")
 result={"audit_log_sha256":sha(p),"public_types":34,"contract_bodies":16,"actual_origin_declarations":len(axioms),"private_declarations":sum(r["private"] for r in axioms.values()),"implementation_owners":7,"renderings":rendered,"origins":origins,"acceptance":"expression/axiom inventory only; independent mathematical review pending"}
 write(dest/"actual-audit-inventory.json",result); return result

def verify(ev,m,dest,old):
 need(m["proof_commit"]==PROOF and m["controller_commit"]==CONTROL and m["action"]=="continuation-maps--breaking-local-fullness" and m["owned_roots"]==OWNED and m["audit_roots"]==[PREFIX+"Audit"] and m["fresh_prerequisite"]==IVT and m["expected_owned_facets"]==48 and m["expected_prerequisite_facets"]==6 and m["borrowed_dependency_files_included"] is False,"Raw scope")
 for p,h in CONTROL_HASHES.items(): need(sha(ev/"controller"/p)==h,"Reviewed controller differs")
 pins=const(ev/"controller/tools/lean/continuation_local_fullness_hosted_4f58.py","PINNED_SOURCES")
 need(len(pins)==15,"Source pin count")
 for p,h in pins.items(): need(sha(ev/"source"/p)==h,"Pinned source differs")
 own=fresh(ev,"run",OWNED,[PREFIX+"Audit"],pins); ivt=fresh(ev,"direct-ivt",[IVT],[],pins)
 nr=native(ev,own,ivt,old); br=boundary(ev,own,ivt,pins); provenance(ev,pins); ar=audit(ev,dest)
 result={"schema":"continuation-local-fullness-independent-evidence-integrity-4f58/v1","status":"exact-fresh-evidence-integrity-verified","proof_commit":PROOF,"controller_commit":CONTROL,"run_id":RUN,"attempt":1,"owned_roots":8,"fresh_prerequisites":1,"owned_facets":len(own["outputs"]),"prerequisite_facets":len(ivt["outputs"]),"native":nr,"boundary":br,"audit_counts":{k:ar[k] for k in ["public_types","contract_bodies","actual_origin_declarations","private_declarations","implementation_owners"]},"audit_log_sha256":ar["audit_log_sha256"],"file_inventory":m["files"],"acceptance":"compiler/artifact/expression-inventory integrity verified; mathematical original-contract acceptance remains independent"}
 write(dest/"integrity-review.json",result); return result

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 for name in ["zip","run-json","artifact-json","destination","old-evidence"]: ap.add_argument("--"+name,required=True,type=Path)
 ap.add_argument("--extract-only",action="store_true"); ap.add_argument("--reference-zip",type=Path); a=ap.parse_args()
 if a.reference_zip:
  need(a.reference_zip.stat().st_size==8072617 and sha(a.reference_zip)=="ec7d3227d403e92d77848bc8be1bc8fe63d4663a564ba1c9ccd7362de65529e1","Original reference ZIP changed")
  ref,_=extract(a.reference_zip,a.old_evidence.parent)
  need(ref==a.old_evidence,"Reference evidence path differs")
 providers(read(a.run_json),read(a.artifact_json),a.zip,a.extract_only)
 ev,m=extract(a.zip,a.destination)
 shutil.copyfile(a.run_json,a.destination/"provider-run.json"); shutil.copyfile(a.artifact_json,a.destination/"provider-artifact.json")
 if a.extract_only: print(json.dumps({"status":"authenticated-raw-extracted","evidence":str(ev),"acceptance":"none"}))
 else:
  r=verify(ev,m,a.destination,a.old_evidence)
  print(json.dumps({k:v for k,v in r.items() if k!="file_inventory"},sort_keys=True))
if __name__=="__main__": main()
