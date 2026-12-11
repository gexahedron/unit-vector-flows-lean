#!/usr/bin/env python3
"""Independent final hosted scope/audit/receipt reconciliation; read only caches."""
import collections,hashlib,json,re,subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[5]
# __file__ is one level deeper than previous local reviewer.
ROOT=Path("/Users/n.ulyanov/.codex/worktrees/reconstruct-open-obligation-reduction-20261210/unit-vector-flows-lean")
sha=lambda b:hashlib.sha256(b).hexdigest()
def enc(j):return (json.dumps(j,ensure_ascii=False,indent=2)+"\n").encode()
def load(p):return json.loads(p.read_bytes())
s=load(HERE/"checkpoint-stream-review.json");assert s["status"]=="PASS_PROVIDER_ZIP_AND_COMPLETE_CHECKPOINT_STREAM"
PRODUCER=s["actual_plan_source_commit"];HEAD=s["contribution_source_commit"]
api=load(HERE/"provider/run-terminal.json");artifact=load(HERE/"provider/artifacts.json")["artifacts"][0];jobs=load(HERE/"provider/jobs-terminal.json")["jobs"]
assert api["id"]==48524277770 and api["run_attempt"]==1 and api["status"]=="completed" and api["conclusion"]=="success" and api["head_sha"]==HEAD and api["path"]==".github/workflows/lean-ci.yml" and api["workflow_id"]==444060126 and api["event"]=="pull_request"
assert api["repository"]["id"]==api["head_repository"]["id"]==1477884363
assert len(jobs)==1 and jobs[0]["id"]==149074769662 and jobs[0]["status"]=="completed" and jobs[0]["conclusion"]=="success"
assert all(x["conclusion"]=="success" for x in jobs[0]["steps"])
assert artifact["id"]==16398398050 and artifact["size_in_bytes"]==s["artifact_zip"]["bytes"] and artifact["digest"]=="sha256:"+s["artifact_zip"]["sha256"] and not artifact["expired"]
assert artifact["workflow_run"]=={"id":48524277770,"repository_id":1477884363,"head_repository_id":1477884363,"head_branch":"codex/compact-escape-formalization-20261210","head_sha":HEAD}
commit=load(HERE/"provider/producer-commit.json");assert commit["sha"]==PRODUCER and [x["sha"] for x in commit["parents"]]==["ddc2111ff6485e9b656cdde41bac2a3cef309ff1",HEAD]
source=load(HERE/"producer-source-bindings.json")
for path,row in source.items():
 b=(HERE/"provider/producer-files"/(path+".txt")).read_bytes();assert sha(b)==row["sha256"] and (ROOT/path).read_bytes()==b
 assert subprocess.check_output(["git","show",HEAD+":"+path],cwd=ROOT)==b
 assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==row["git_blob"]
run=HERE/s["selected_run"];plan=load(run/"plan.json");records=load(run/"strict-results.json")["records"]
assert plan["changed_paths"]==["JainFirst/Analysis/CompactEscape.lean","JainFirst/Analysis/CompactEscapeAudit.lean","ci/lean/contributions/compact-escape-20261210.json"] and plan["base"]==plan["comparison_base"]==commit["parents"][0]["sha"]
for path,h in s["identity"]["configuration"].items():assert h==source[path]["sha256"]
IMPL=plan["roots"][0];AUDIT=plan["roots"][1]
# Cross-check compiler-produced direct header metadata from the actual fresh files.
actual_imports={}
for module in plan["roots"]:
 d=load(run/"strict"/Path(*module.split(".")).with_suffix(".ilean"));assert d["module"]==module;actual_imports[module]=[x[0] for x in d["directImports"]]
assert actual_imports=={IMPL:["Mathlib.Topology.Sequences","Mathlib.Algebra.Order.Archimedean.Real.Basic"],AUDIT:[IMPL,IMPL,"Lean"]}
# Actual strict log, not the incremental duplicate.
log=(run/"logs"/(AUDIT+".log")).read_text();rows=collections.defaultdict(list)
for line in log.splitlines():
 m=re.fullmatch(r"(COMPACT_ESCAPE_[A-Z_]+) (.*)",line);assert m,line;rows[m[1]].append(json.loads(m[2]))
public=rows["COMPACT_ESCAPE_PUBLIC"];decls=rows["COMPACT_ESCAPE_DECL"];summary=rows["COMPACT_ESCAPE_SUMMARY"];scope=rows["COMPACT_ESCAPE_AUDIT_SCOPE"]
assert len(public)==2 and len(decls)==3 and len(summary)==len(scope)==1 and not rows["COMPACT_ESCAPE_AUDIT_LOCAL"]
heads={IMPL+".eventually_not_mem_compact_of_no_divergent_subsequence",IMPL+".exists_ray_bound_of_no_divergent_subsequence"};axioms={"propext","Classical.choice","Quot.sound"}
assert {r["name"] for r in public}==heads and {r["name"] for r in decls if r["required_public"]}==heads
for r in public:assert r["exact_contract_defeq"] and r["kind"]=="theorem" and r["level_parameters"]==["u_1"] and '⋯' not in r["type"] and "FirstCountableTopology" in r["type"]
for r in decls:
 assert r["module"]==IMPL and r["kind"]=="theorem" and not r["unsafe"] and not r["partial"] and set(r["axioms"])==axioms and '⋯' not in r["type"]
 assert r["type"]==next((p["type"] for p in public if p["name"]==r["name"]),r["type"])
assert sum(r["private"] for r in decls)==sum(r["internal_name_diagnostic"] for r in decls)==1
assert summary[0]["origins"]==1 and summary[0]["declarations"]==3 and summary[0]["private"]==1 and summary[0]["exported"]==summary[0]["required_public"]==2 and set(summary[0]["distinct_axioms"])==axioms
assert scope[0]["audit_local_declarations_visible_before_command_finishes"]==0 and not scope[0]["audit_local_mathematical_credit"] and not scope[0]["later_audit_compiler_helpers_covered_as_implementation"]
providerlog=(HERE/"provider/job-149074769662.decoded.log").read_text()
assert "HEAD is now at 818bc7a9 Merge "+HEAD in providerlog and "Ran 71 tests" in providerlog
assert "leanprover/lean4:v4.36.0 installed - Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117" in providerlog
assert "Attempting to download 9117 file(s) from leanprover-community/mathlib4 cache at https://cache.mathlib.org/mathlib4-master" in providerlog and "Decompressed 9117 file(s)" in providerlog
assert "Cache restored from key: lean-v1-46bc52e7df9951794fac271d46a5013a-ddc2111ff6485e9b656cdde41bac2a3cef309ff1-1" in providerlog
# Strip first-party timestamp wrapper only; compare fresh origin/type rows exactly.
lines=[re.sub(r"^\ufeff?\d{4}-\d\d-\d\dT\S+Z ","",l) for l in providerlog.splitlines()]
starts=[i for i,l in enumerate(lines) if l.startswith("+ ") and "-o " in l and "/strict/JainFirst/Analysis/CompactEscapeAudit.olean" in l];assert len(starts)==1
provider_rows=[l for l in lines[starts[0]+1:] if l.startswith("COMPACT_ESCAPE_")]
assert provider_rows==log.splitlines()
# Exact-byte correlations for ONLY the26 nonarchived receipt entries.
# These copies are explicitly local samples, not invented original Linux files.
roles=load(HERE/"actual-import-input-roles.json");correlations={};underlying={}
for path,row in roles.items():
 if row["role"]=="official-toolchain-distribution":local=Path("/Users/n.ulyanov/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean")/path.split("/lib/lean/",1)[1]
 elif row["role"]=="official-mathlib-cache-component":local=ROOT/".lake"/path.split("/.lake/",1)[1]
 else:continue
 data=local.read_bytes();assert sha(data)==row["sha256"]
 if row["independently_verified_checkpoint_byte_matches"]:
  assert not row["auxiliary_recipe_metadata_not_kernel_input"];underlying[path]={"local_path":str(local),"sha256":sha(data),"checkpoint_matches":row["independently_verified_checkpoint_byte_matches"]};continue
 assert len(data)<1024**2
 role="toolchain-identical-byte-sample" if row["role"]=="official-toolchain-distribution" else "auxiliary-recipe-metadata-identical-byte-sample"
 name=role+"/"+str(len(correlations)).zfill(2)+"-"+local.name
 dest=HERE/"input-byte-correlations"/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
 correlations[path]={"role":role,"local_source":str(local),"sample":str(dest.relative_to(HERE)),"bytes":len(data),"sha256":sha(data),"matches_authenticated_Linux_receipt":True,"not_an_original_Linux_file_or_native_basis_acceptance":True}
assert len(correlations)==26 and len(underlying)==12
assert sum(v["role"].startswith("toolchain") for v in correlations.values())==12
assert sum(v["role"].startswith("auxiliary") for v in correlations.values())==14
(HERE/"input-byte-correlations.json").write_bytes(enc({"samples":correlations,"all12_underlyingMathlib_companions_also_match_authenticated_checkpoint_bytes":underlying,"scope":"Exact byte/hash correlation only. These26 local copies are labelled as local samples; official Linux producer lineage comes from authenticated hosted installation/cache restore, not a Mac seed or receipt translation. Fourteen .hash/.trace entries are auxiliary stability metadata, not kernel inputs. No cache was restored or written."}))
(HERE/"actual-public-types-and-origin-audit.json").write_bytes(enc({"public":public,"declarations":decls,"summary":summary[0],"audit_scope":scope[0],"checkpoint_strict_log_sha256":sha(log.encode()),"first_party_job_strict_rows_exact":True}))
# Preserve local report byte identity, never rewrite its former gap retrospectively.
local_frozen={"review.json":"8121c052e709154d73dfaaaed5e94f89b7e2766449c081d09bbd5ff1a98e0ff6","report.md":"ebf390f67316c5bfbe10de4472c7ea1e35d06276ee46a30198ab1137459ab947"}
for p,h in local_frozen.items():assert sha((HERE.parent/p).read_bytes())==h
result={"schema":"compact-escape-independent-hosted-evidence-review/v1","reviewer":"/root/trine_artifact_review","decision":"PASS_AUTHENTICATED_HOSTED_FRESH_OWNED_EVIDENCE","acceptance_scope":"Exact two-root contribution source8e342f95 compiled at authenticated integration producer818bc7a9; checkpoint cache/progress retains no blanket mathematical acceptance.","action":plan["action"],"source_roles":{"contribution_commit":HEAD,"actual_plan_and_checkout_commit":PRODUCER,"actual_executed_workflow_commit":PRODUCER,"producer_parents":[x["sha"] for x in commit["parents"]],"producer_tree":commit["tree"]["sha"],"owned_configuration_control_source_blob_equality":True},"provider":{"repository":"gexahedron/unit-vector-flows-lean","repository_id":1477884363,"run":48524277770,"attempt":1,"job":149074769662,"artifact_id":16398398050,"artifact_name":"lean-checkpoint-1","status":"completed","conclusion":"success","workflow_id":444060126,"workflow_path":".github/workflows/lean-ci.yml","head_sha":HEAD},"artifact_zip":s["artifact_zip"],"inner_archive":s["inner_archive"],"checkpoint_metadata_sha256":s["checkpoint_metadata_sha256"],"all77597_inventoried_file_hashes_verified":True,"unpacked_bytes_streamed_not_restored":s["unpacked_bytes_streamed_not_materialized"],"strict_run":"1796899554105920714","roots":plan["roots"],"audits":plan["audits"],"fresh_owned_companions_rehashed":12,"recorded_direct_input_roles":{"total":44,"fresh_owned_implementation_companions":6,"official_Mathlib_companions_correlated_to_verified_checkpoint_bytes":12,"official_toolchain_distribution_companions_identical_byte_samples":12,"auxiliary_hash_trace_stability_metadata_identical_byte_samples":14,"auxiliary_metadata_is_not_kernel_input":True},"actual_imports":actual_imports,"nonowned_Jain_or_TauCeti_project_inputs":[],"borrowed_Jain_namespace":[],"private_generated_exhaustive_audit":{"implementation_origins":1,"declarations":3,"private_generated_helpers":1,"required_public_theorems":2,"all_types_complete_and_public_contracts_independently_elaborated_defeq":True,"recursive_axioms":sorted(axioms),"unsafe":0,"partial":0,"audit_meta_helpers_not_implementation_credit":True},"official_external_lineage":{"pinned_Lean_install_authenticated_in_job":True,"linux_compiler_sha256":s["identity"]["compiler_sha256"],"official_Mathlib_cache_source":"https://cache.mathlib.org/mathlib4-master","official_cache_files_downloaded_and_decompressed":9117,"common_Lake_build_completed":True,"configuration_lockfiles_verified_unchanged":True,"Mac_seed_qualified_as_Linux_basis":False,"earlier_local_lineage_gap_resolved_for_this_separate_hosted_producer":True},"original_local_review_preserved_verbatim":local_frozen,"no_receipt_or_source_role_normalization":True,"no_status_or_canonical_metadata_edits":True,"no_Lean_or_builds_or_cache_writes":True,"remaining_gates_outside_this_evidence_review":["independent original-contract reviewer final binding to this actual hosted transcript","root current-main source compatibility and blueprint publication review"],"files_sha256":{p:sha((HERE/p).read_bytes()) for p in ["checkpoint-stream-review.json","producer-source-bindings.json","actual-import-input-roles.json","input-byte-correlations.json","actual-public-types-and-origin-audit.json","provider/run-terminal.json","provider/producer-commit.json","provider/artifacts.json","provider/jobs-terminal.json","provider/job-149074769662.decoded.log"]}}
(HERE/"independent-hosted-evidence-review.json").write_bytes(enc(result))
assert sum(p.stat().st_size for p in HERE.rglob("*") if p.is_file())<128*1024**2
print(json.dumps({"decision":result["decision"],"report_path":str(HERE/"independent-hosted-evidence-review.json"),"sha256":sha((HERE/"independent-hosted-evidence-review.json").read_bytes()),"input_samples":len(correlations),"materialized_total_bytes":sum(p.stat().st_size for p in HERE.rglob("*") if p.is_file())},indent=2))
