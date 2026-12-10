#!/usr/bin/env python3
"""Independent read-only local fresh evidence review; never invokes Lean."""
import collections, hashlib, io, json, os, re, subprocess, tarfile
from pathlib import Path, PurePosixPath
ROOT=Path(__file__).resolve().parents[5];HERE=Path(__file__).resolve().parent
CAMPAIGN=HERE.parents[1];RUNID="1796898120307960000";OLDID="1796898004984918000"
RUN=ROOT/".lean-ci/runs"/RUNID;OLD=RUN.parent/OLDID;COMMIT="8e342f9580bfc4bb190da0c334ca77a512af7f0f"
ACTION="generic-topology--escape-from-unique-limits";IMPL="JainFirst.Analysis.CompactEscape";AUDIT=IMPL+"Audit";ROOTS=[IMPL,AUDIT]
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(j):return (json.dumps(j,ensure_ascii=False,indent=2)+"\n").encode()
def load(p):return json.loads(p.read_bytes())
def git(*args):return subprocess.check_output(["git",*args],cwd=ROOT)
plan=load(RUN/"plan.json");summary=load(RUN/"summary.json");results=load(RUN/"strict-results.json");inherited=load(RUN/"strict-inherited.json")
assert plan["source_commit"]==COMMIT and plan["roots"]==ROOTS and plan["audits"]==[AUDIT] and plan["action"]==ACTION and not plan["whole_project"]
assert summary["plan"]==plan and summary["status"]=="strict-roots-passed-review-required" and summary["exit_code"]==0
assert summary["acceptance"]=="none"
source_paths=["JainFirst/Analysis/CompactEscape.lean","JainFirst/Analysis/CompactEscapeAudit.lean","ci/lean/contributions/compact-escape-20261210.json"]
assert sorted(plan["changed_paths"])==sorted(source_paths)
assert git("diff-tree","--no-commit-id","--name-only","-r",COMMIT).decode().splitlines()==source_paths
sources={}
for p in source_paths:
 b=(ROOT/p).read_bytes();g=git("show",COMMIT+":"+p);assert b==g
 sources[p]={"sha256":sha(b),"git_blob":git("rev-parse",COMMIT+":"+p).decode().strip(),"bytes":len(b)}
assert sources[source_paths[0]]["sha256"]==plan["source_sha256"][IMPL]=="5c8201a5b8b3e91e79dd2ebe56ae2f13124998328fd36edbc8a451cf6cea32ae"
assert sources[source_paths[1]]["sha256"]==plan["source_sha256"][AUDIT]=="e685d176c945af5950d50f7c6d0eff3066222495fbf5f032047e2a87287a4690"
manifest=load(ROOT/source_paths[2]);assert manifest=={"action":ACTION,"roots":[IMPL],"audits":[AUDIT]}
assert inherited["borrowed"]=={} and inherited["inputs_stable"] and inherited["owned_roots"]==ROOTS
records=results["records"];assert [x["module"] for x in records]==ROOTS
inputs={};outputs={};logs={};compilers={};fresh_inode_checks={}
for row in records:
 m=row["module"];assert row["status"]=="passed" and row["exit_code"]==0 and row["inputs_stable"]
 assert row["source_sha256"]==plan["source_sha256"][m]
 assert all(o in row["compiler_command"] for o in ["-DwarningAsError=true","-j1","-M4096"])
 assert str(RUN/"strict"/Path(*m.split(".")).with_suffix(".olean")) in row["compiler_command"]
 compiler=Path(row["compiler_command"][0]).resolve();h=sha(compiler.read_bytes());assert h==row["compiler_sha256"]==summary["identity"]["compiler_sha256"];compilers[str(compiler)]={"sha256":h,"bytes":compiler.stat().st_size}
 log=RUN/"logs"/(m+".log");assert sha(log.read_bytes())==row["log_sha256"];logs[str(log.relative_to(RUN))]={"sha256":row["log_sha256"],"bytes":log.stat().st_size}
 assert len(row["outputs_sha256"])==6
 for p,h in row["imports_sha256"].items():
  q=Path(p);assert sha(q.read_bytes())==h;inputs[p]={"sha256":h,"bytes":q.stat().st_size}
 for p,h in row["outputs_sha256"].items():
  q=RUN/p;assert q.is_file() and not q.is_symlink() and sha(q.read_bytes())==h
  outputs[p]={"sha256":h,"bytes":q.stat().st_size}
  local=ROOT/".lake/build/lib/lean"/Path(p).relative_to("strict")
  if local.is_file():assert (q.stat().st_dev,q.stat().st_ino)!=(local.stat().st_dev,local.stat().st_ino)
  fresh_inode_checks[p]=True
assert len(inputs)==44 and len(outputs)==12
assert {p.relative_to(RUN).as_posix() for p in (RUN/"strict").rglob("*") if p.is_file()}==set(outputs)
for p,h in records[0]["outputs_sha256"].items():assert records[1]["imports_sha256"][str(RUN/p)]==h
actual_imports={}
for m in ROOTS:
 ilean=load(RUN/"strict"/Path(*m.split(".")).with_suffix(".ilean"));assert ilean["module"]==m
 actual_imports[m]=[x[0] for x in ilean["directImports"]]
assert actual_imports[IMPL]==["Mathlib.Topology.Sequences","Mathlib.Algebra.Order.Archimedean.Real.Basic"]
assert actual_imports[AUDIT]==[IMPL,IMPL,"Lean"]
assert not any("JainFirst" in p and not p.startswith(str(RUN/"strict/JainFirst/Analysis/CompactEscape")) for p in inputs)
config={}
for p,h in summary["identity"]["configuration"].items():
 b=(ROOT/p).read_bytes();assert sha(b)==h and git("show",COMMIT+":"+p)==b;config[p]=h
controls={}
for p in ["tools/lean/ci.py","tools/lean/lean_gate.py","tools/lean/local_ci.py"]:
 b=(ROOT/p).read_bytes();assert git("show",COMMIT+":"+p)==b;controls[p]={"sha256":sha(b),"git_blob":git("rev-parse",COMMIT+":"+p).decode().strip()}
# Reconcile the ACTUAL audit log, not an earlier incremental printout.
raw=(RUN/"logs"/(AUDIT+".log")).read_text();rows=collections.defaultdict(list)
for line in raw.splitlines():
 match=re.fullmatch(r"(COMPACT_ESCAPE_[A-Z_]+) (.*)",line);assert match,line
 rows[match[1]].append(json.loads(match[2]))
public=rows["COMPACT_ESCAPE_PUBLIC"];decls=rows["COMPACT_ESCAPE_DECL"];s=rows["COMPACT_ESCAPE_SUMMARY"];scope=rows["COMPACT_ESCAPE_AUDIT_SCOPE"]
assert len(public)==2 and len(decls)==3 and len(s)==len(scope)==1 and not rows["COMPACT_ESCAPE_AUDIT_LOCAL"]
heads={IMPL+".eventually_not_mem_compact_of_no_divergent_subsequence",IMPL+".exists_ray_bound_of_no_divergent_subsequence"}
assert {r["name"] for r in public}==heads and {r["name"] for r in decls if r["required_public"]}==heads
allowed={"propext","Classical.choice","Quot.sound"}
for r in public:
 assert r["kind"]=="theorem" and r["exact_contract_defeq"] and r["level_parameters"]==["u_1"] and r["module"]==IMPL
 assert '⋯' not in r["type"] and '...' not in r["type"] and "FirstCountableTopology" in r["type"]
for r in decls:
 assert r["module"]==IMPL and r["kind"]=="theorem" and not r["unsafe"] and not r["partial"] and set(r["axioms"])==allowed
 assert '⋯' not in r["type"]
 assert r["type"]==next((p["type"] for p in public if p["name"]==r["name"]),r["type"])
assert sum(r["private"] for r in decls)==1 and sum(r["internal_name_diagnostic"] for r in decls)==1
assert s[0]["declarations"]==3 and s[0]["origins"]==1 and s[0]["private"]==1 and s[0]["required_public"]==2 and s[0]["exported"]==2 and s[0]["auxiliary_not_required"]==1 and set(s[0]["distinct_axioms"])==allowed
assert scope[0]["audit_local_declarations_visible_before_command_finishes"]==0 and not scope[0]["audit_local_mathematical_credit"] and not scope[0]["later_audit_compiler_helpers_covered_as_implementation"]
# Full textual external closure is independently rebound at the ACTUAL target.
pre=load(CAMPAIGN/"agents/build-baseline/external-closure.json");mods=pre["modules"]
assert len(mods)==3621 and not pre["nonowned_Jain_or_TauCeti_roots"]
toolchain=Path(next(iter(compilers))).parent.parent
owners={p["name"]:ROOT/".lake/packages"/p["name"] for p in load(ROOT/"lake-manifest.json")["packages"]}
owners.update(toolchain=toolchain/"src/lean",toolchainLake=toolchain/"src/lean/lake")
closure={};external_bytes=0
for m,row in mods.items():
 assert not m.startswith(("JainFirst.","TauCeti."))
 p=owners[row["owner"]]/row["relative_path"];b=p.read_bytes();assert sha(b)==row["source_sha256"];external_bytes+=len(b)
 assert all(dep in mods for dep in row["direct_imports"])
 closure[m]={"owner":row["owner"],"relative_path":row["relative_path"],"source_sha256":sha(b),"direct_imports":row["direct_imports"]}
seen=set();queue=["Mathlib.Topology.Sequences","Mathlib.Algebra.Order.Archimedean.Real.Basic","Lean","Init"]
while queue:
 m=queue.pop()
 if m in seen:continue
 seen.add(m);queue.extend(closure[m]["direct_imports"])
assert seen==set(mods)
package_heads={}
for row in load(ROOT/"lake-manifest.json")["packages"]:
 package=ROOT/".lake/packages"/row["name"];head=subprocess.check_output(["git","--no-optional-locks","-C",str(package),"rev-parse","HEAD"],text=True).strip();assert head==row["rev"];package_heads[row["name"]]=head
# Portable parent packet: authenticate the exact nine files, safe archive names/types,
# and each decompressed member against both recorded AND actual fresh bytes.
packet=CAMPAIGN/"local-source-qualified";pm=load(packet/"manifest.json");assert pm["source_commit"]==COMMIT and pm["run"]==str(RUN.relative_to(ROOT)) and pm["compiler_evidence_only"]
assert len(pm["files"])==9
assert {p.relative_to(packet).as_posix() for p in packet.rglob("*") if p.is_file()}==set(pm["files"])|{"manifest.json"}
for p,h in pm["files"].items():
 q=packet/p;assert q.is_file() and not q.is_symlink() and sha(q.read_bytes())==h
 if p!="owned-strict-outputs.tar.gz":assert q.read_bytes()==(RUN/p).read_bytes()
archive=packet/"owned-strict-outputs.tar.gz";members={};archive_names=set();directories=set()
allowed_dirs={str(parent) for p in outputs for parent in PurePosixPath(p).parents if str(parent)!="."}
with tarfile.open(archive,mode="r:gz") as tf:
 for member in tf:
  path=PurePosixPath(member.name);assert not path.is_absolute() and '..' not in path.parts and str(path)==member.name and member.name not in archive_names
  archive_names.add(member.name)
  if member.isdir():
   assert member.name in allowed_dirs and member.size==0
   directories.add(member.name);continue
  assert member.isfile() and member.name in outputs and member.size==outputs[member.name]["bytes"] and member.size<16*1024*1024
  data=tf.extractfile(member).read();assert sha(data)==outputs[member.name]["sha256"] and data==(RUN/member.name).read_bytes();members[member.name]={"sha256":sha(data),"bytes":len(data)}
assert set(members)==set(outputs) and directories==allowed_dirs
oldplan=load(OLD/"plan.json");assert oldplan["source_sha256"]==plan["source_sha256"] and oldplan["source_commit"]=="61607d9d81dc6be81a988d753e797a2e6d5eaa59" and oldplan["changed_paths"]==[]
for p in source_paths:assert subprocess.run(["git","cat-file","-e",oldplan["source_commit"]+":"+p],cwd=ROOT,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode!=0
assert (OLD/"logs"/(AUDIT+".log")).read_bytes()==(RUN/"logs"/(AUDIT+".log")).read_bytes()
# Preserve bounded original text/source evidence in the OWNED packet only.
original=HERE/"original";original.mkdir(exist_ok=True)
for p in ["plan.json","summary.json","strict-results.json","strict-inherited.json","logs/"+IMPL+".log","logs/"+AUDIT+".log","logs/fresh-driver.log","logs/incremental.log"]:
 dst=original/RUNID/p;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes((RUN/p).read_bytes())
for p in ["plan.json","summary.json","strict-results.json","strict-inherited.json"]:
 dst=original/OLDID/p;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes((OLD/p).read_bytes())
for p in source_paths:
 dst=original/"source"/(p+".txt");dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes((ROOT/p).read_bytes())
(original/"portable-manifest.json").write_bytes((packet/"manifest.json").read_bytes())
(HERE/"actual-public-types-and-origin-audit.json").write_bytes(enc({"public":public,"declarations":decls,"summary":s[0],"audit_scope":scope[0]}))
(HERE/"input-output-and-control-bindings.json").write_bytes(enc({"source":sources,"configuration":config,"compiler":compilers,"controls":controls,"actual_ilean_direct_imports":actual_imports,"recorded_direct_input_files_rehashed":inputs,"strict_outputs_rehashed":outputs,"fresh_owned_inodes_distinct":fresh_inode_checks,"logs":logs,"portable_archive":{"path":str(archive.relative_to(ROOT)),"sha256":sha(archive.read_bytes()),"bytes":archive.stat().st_size,"members":members,"safe_parent_directory_entries":sorted(directories)},"package_heads":package_heads,"external_source_closure_preflight_sha256":sha((CAMPAIGN/"agents/build-baseline/external-closure.json").read_bytes()),"external_source_closure_rebound_count":len(closure),"external_source_bytes_rehashed":external_bytes,"textual_closure_is_not_compiled_external_recipe_or_lineage_qualification":True}))
result={"schema":"compact-escape-independent-local-evidence-review/v1","reviewer":"/root/trine_artifact_review","verdict":"PASS_GIT_SOURCE_QUALIFIED_FRESH_LOCAL_COMPILER_AND_AUDIT_EVIDENCE","acceptance":"LOCAL_EVIDENCE_ONLY; authoritative hosted/external-lineage qualification separate; no status promotion","source_commit":COMMIT,"action":ACTION,"run":str(RUN.relative_to(ROOT)),"roots":ROOTS,"root_exit_codes":[r["exit_code"] for r in records],"owned_fresh_output_companions":len(outputs),"recorded_direct_input_files_rehashed":len(inputs),"no_borrowed_project_outputs":True,"nonowned_Jain_or_TauCeti_dependencies":[],"actual_ilean_direct_imports":actual_imports,"declaration_audit":{"origins":1,"declarations":3,"required_public_theorems":2,"private_generated_helpers":1,"all_origins_recursive_axioms":sorted(allowed),"complete_public_types_exact_defeq":True,"audit_local_visible_before_finish":0,"later_audit_helpers_claimed_as_implementation":False},"portable_packet_manifest_sha256":sha((packet/"manifest.json").read_bytes()),"portable_archive_sha256":sha(archive.read_bytes()),"portable_archive_safe_exact_12_outputs":True,"earlier_diagnostic":{"run":str(OLD.relative_to(ROOT)),"source_commit_in_plan":oldplan["source_commit"],"owned_files_absent_from_that_commit":True,"source_and_audit_bytes_identical_to_current":True,"not_retroactively_git_qualified":True},"git_source_gap_resolved_for_current_run_only":True,"inherited_external_qualification_gap":"Mac package-only seed and source/hash/recipe availability do not by themselves establish authenticated compiled external-artifact lineage; current report checks44 actual direct input hashes, not every external binary or its producer. No authoritative Linux artifact reviewed here.","external_textual_source_modules_rehashed":3621,"hosted_run_reported_by_parent_pending":"48524277770 attempt1 job149074769662; not queried or qualified by this reviewer","status_promotion":False,"canonical_or_cache_edits":False,"controls_unchanged_from_source_commit":True,"original_files_sha256":{p.relative_to(HERE).as_posix():sha(p.read_bytes()) for p in sorted(original.rglob("*")) if p.is_file()},"owned_results_sha256":{p:sha((HERE/p).read_bytes()) for p in ["actual-public-types-and-origin-audit.json","input-output-and-control-bindings.json"]},"operations":"Read source/Git blobs/local receipts,44 direct compiler inputs,12 fresh outputs,source-only external closure and25KB portable archive; save only own review packet. No Lean/build/cache writes,Git mutation,network,external model or subagent consultation."}
(HERE/"review.json").write_bytes(enc(result))
print(json.dumps({k:result[k] for k in ["verdict","source_commit","run","owned_fresh_output_companions","recorded_direct_input_files_rehashed","external_textual_source_modules_rehashed","portable_archive_sha256","git_source_gap_resolved_for_current_run_only"]},indent=2))
