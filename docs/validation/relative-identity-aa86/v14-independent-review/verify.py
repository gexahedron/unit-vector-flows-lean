#!/usr/bin/env python3
"""Read-only independent V14 archive/receipt/audit review. Never runs Lean or Lake."""
from pathlib import Path, PurePosixPath
from collections import Counter
import hashlib, importlib.util, json, re, stat, zipfile

HERE = Path(__file__).resolve().parent
REPO = Path("/workspace/scratch/aa863d75ef25/recovered-repo")
RECOVERY = Path("/workspace/library-files/jain-aa863-v14-evidence-recovery")
SOURCE = "2a2f3e7872c69b925ab55e7051879c1602fb64f5"
RUN_ID = "1796899948931049764"
PREFIX = "JainFirst.Unconditional.RelativeIdentityRegularity."
REMOTE_ROOT = "/home/runner/work/unit-vector-flows-lean/unit-vector-flows-lean"
REMOTE_SOURCE = REMOTE_ROOT + "/source"
REMOTE_OUTPUT = REMOTE_ROOT + "/identity-cache-aa863/proof-evidence"
REMOTE_RUN = REMOTE_OUTPUT + "/state/runs/" + RUN_ID
ARCHIVE_RUN = "proof-evidence/state/runs/" + RUN_ID + "/"
FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
sha = lambda b: hashlib.sha256(b).hexdigest()
blob = lambda b: hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
def require(ok, message):
    if not ok: raise ValueError(message)
def unique(pairs):
    d = {}
    for k,v in pairs:
        require(k not in d, "duplicate JSON key: " + k)
        d[k] = v
    return d
def reject(x): raise ValueError("non-finite JSON: " + x)
def js(b): return json.loads(b, object_pairs_hook=unique, parse_constant=reject)
x = js((HERE/"expected.json").read_bytes())
c = x["control"]
require(c["source_commit"] == SOURCE, "wrong frozen source")
roots = c["proof"]["expected"]["roots"] + c["proof"]["expected"]["audits"]
require(len(roots) == len(set(roots)) == 16, "root count")
rootset = set(roots)
native_names = {ARCHIVE_RUN+"strict/"+m.replace(".","/")+f for m in roots for f in FACETS}
require(len(native_names) == 96, "facet count")
raw_zip = (RECOVERY/"evidence.zip").read_bytes()
require(len(raw_zip)==19134955 and sha(raw_zip)=="59e5e6c4b6f220a2ff718c59e97905f798b4a5a217144ac2bf75941f1b360245", "whole archive")
del raw_zip
entries, bodies = {}, {}
with zipfile.ZipFile(RECOVERY/"evidence.zip") as z:
    infos=z.infolist()
    require(len(infos)==311 and sum(i.file_size for i in infos)==75655586, "exact observed archive bounds")
    for i in infos:
        n=i.filename; parts=n.rstrip("/").split("/")
        require(n and n not in entries and "\\" not in n and "\0" not in n and not n.startswith("/") and all(p not in ("",".","..") for p in parts), "unsafe/duplicate member: "+n)
        mode=(i.external_attr>>16)&0xFFFF
        require(stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR), "unsupported type: "+n)
        require(not i.flag_bits&1 and i.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED), "unsupported encoding: "+n)
        require(0<=i.file_size<=48*1024*1024, "member exceeds existing 48MiB bound")
        donor=n=="donor-checkpoint.json"
        text=PurePosixPath(n).suffix in (".json",".log",".txt",".sha256")
        require(i.is_dir() or text or n in native_names, "unrecognized nontext member: "+n)
        h=hashlib.sha256(); size=0; out=bytearray() if text and not donor and not i.is_dir() else None
        with z.open(i) as f:
            while True:
                b=f.read(65536)
                if not b: break
                size+=len(b); require(size<=i.file_size,"member overflow")
                h.update(b)
                if out is not None: out.extend(b)
        require(size==i.file_size,"member length")
        if out is not None:
            b=bytes(out); b.decode("utf-8",errors="strict"); bodies[n]=b
        entries[n]={"sha256":h.hexdigest(),"bytes":size,"crc32":format(i.CRC,"08x"),"compressed_bytes":i.compress_size,"mode":mode,"transport":"hash-only-donor-map" if donor else "utf8-body" if out is not None else "directory" if i.is_dir() else "hash-only-owned-native-facet"}
require(set(n for n in entries if "/strict/" in n)==native_names,"strict archive exact owned facets")
require(len(bodies)==214 and len([n for n in entries if entries[n]["transport"]=="hash-only-donor-map"])==1,"text/donor coverage")
g=js(bodies["proof-evidence/guard.json"])
require(sha(bodies["proof-evidence/guard.json"])=="1f7fb3cac033e365c1356e7cb3e649d286c7118982572a01f32307bfb9d77967","guard hash")
require(g["source_commit"]==SOURCE and g["source_git_blobs"]=={m:v["git_blob"] for m,v in c["modules"].items()},"guard source/blob set")
require(g["source_sha256"]==x["sourceSHA"] and len(g["source_sha256"])==80,"guard source SHA set")
require(g["verification_files"]==c["verification_files"],"verifier binding")
require(g["requested_roots"]==c["proof"]["expected"]["roots"] and g["requested_audits"]==c["proof"]["expected"]["audits"],"scope")
require(g["identity"]["compiler_sha256"]==c["compiler_sha256"],"compiler")
require(g["identity"]["compiler_version"]=="Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)","compiler version")
require(g["identity"]["configuration"]=={p:c["configuration_sha256"][p] for p in ("lean-toolchain","lakefile.toml","lake-manifest.json")},"config")
require(g["inputs_stable"] is True and g["exit_code"]==0 and g["status"]=="guarded-checks-complete","stable success")
# Rehash the same 90 immutable inputs already bound to source commit during prelaunch.
source_bytes={}
for m,r in c["modules"].items():
    b=(REPO/(m.replace(".","/")+".lean")).read_bytes()
    require(blob(b)==r["git_blob"] and sha(b)==g["source_sha256"][m],"local exact source: "+m)
    imports=sorted(set(re.findall(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)",b.decode(),re.M)))
    require(imports==r["imports"],"imports: "+m)
    source_bytes[m]=b
for p,r in c["verification_files"].items():
    b=(REPO/p).read_bytes(); require(blob(b)==r["git_blob"] and sha(b)==r["sha256"],"verification input: "+p)
for p,h in c["configuration_sha256"].items(): require(sha((REPO/p).read_bytes())==h,"config/controller: "+p)
spec_b=(REPO/c["proof"]["contribution"]).read_bytes()
require(blob(spec_b)==c["proof"]["contribution_git_blob_sha"],"contribution")
spec=js(spec_b); inventory=js((REPO/"docs/validation/relative-identity-aa86/public-inventory.json").read_bytes())
require(spec["action"]==c["proof"]["expected"]["action"] and spec["roots"]==c["proof"]["expected"]["roots"] and spec["audits"]==c["proof"]["expected"]["audits"],"manifest agreement")
require(len(c["modules"])+len(c["verification_files"])+len(c["configuration_sha256"])+1==90,"90 inputs")
# All exact no-build boundary probes, including the full owned boundary.
pr={p["name"]:p for p in g["probes"]}
require(len(pr)==len(g["probes"])==27,"probes")
def probe(n,modules):
    p=pr[n]; modules=sorted(set(modules)-{"Lean"})
    require(p["modules"]==modules and p["exit_code"]==0,"probe scope/status: "+n)
    command=["lake","--no-ansi","--wfail","--no-build","build",*["+"+m+":olean" for m in modules]] if modules else []
    require(p["command"]==command,"probe command: "+n)
for stage in c["warmup_stages"]:
    ms=stage["modules"]; probe("stage-"+stage["name"],{d for m in ms for d in c["modules"][m]["imports"] if d not in ms})
for r in g["owned_results"]: probe(r["name"],c["modules"][r["module"]]["imports"])
probe("complete-owned-import-boundary",{d for m in roots for d in c["modules"][m]["imports"] if d not in rootset})
require(g["complete_non_owned_boundary"] is True,"complete boundary")
require(len(g["warmups"])==11 and [len(w["roots"]) for w in g["warmups"]]==[5,16,8,1,1,1,1,1,1,9,20],"stages")
for st,w in zip(c["warmup_stages"],g["warmups"]):
    require(w["roots"]==sorted(st["modules"]) and w["name"]=="stage-"+st["name"],"stage target set")
    require(w["status"]=="passed" and w["exit_code"]==0,"warmup success")
require(len(g["owned_results"])==15 and {r["module"] for r in g["owned_results"]}==set(spec["roots"]),"owned scope")
require(all(r["status"]=="passed" and r["exit_code"]==0 for r in g["owned_results"]),"owned success")
require(g["passed_incremental_owned_roots"]==sorted(spec["roots"]),"passed owned set")
# Every guard-selected body, common receipt, and exact strict native facet.
needed={}; commons=[]
def need(n,h=None):
    require(n in bodies,"required full body: "+n)
    actual=sha(bodies[n]); require(h is None or h==actual,"body hash: "+n)
    needed[n]=actual
for p in g["probes"]: need("proof-evidence/probes/"+p["name"]+".log",p["log_sha256"])
for b in g["warmups"]+g["owned_results"]+[g["full_fresh"]]:
    label=b["name"]; planfile="proof-evidence/plans/"+label+".json"
    need(planfile,b["plan_sha256"]); need("proof-evidence/logs/"+label+"-build.log",b["log_sha256"]);need("proof-evidence/logs/"+label+"-plan.log")
    path=b["common_latest"]["run"]; match=re.fullmatch(re.escape(REMOTE_OUTPUT)+r"/state/runs/([0-9]+)",path)
    require(match is not None,"run path")
    p="proof-evidence/state/runs/"+match.group(1)+"/"
    for n in ("plan.json","summary.json","logs/incremental.log"): need(p+n)
    plan=js(bodies[p+"plan.json"]); summary=js(bodies[p+"summary.json"])
    require(plan==js(bodies[planfile])==summary["plan"],"plan equality: "+label)
    require(plan["schema"]==summary["schema"]=="jain-lean-checkpoint-v1","common schema")
    require(plan["source_commit"]==SOURCE and plan["whole_project"] is False,"plan source/whole")
    require(plan["roots"]==b["roots"] and plan["source_sha256"]=={m:g["source_sha256"][m] for m in b["roots"]},"plan roots/hashes")
    require(summary["identity"]==g["identity"] and summary["exit_code"]==b["exit_code"]==0,"summary identity/status")
    require(summary["status"]==b["common_latest"]["status"] and summary["acceptance"]=="none","summary boundary")
    require(bodies[p+"logs/incremental.log"] in bodies["proof-evidence/logs/"+label+"-build.log"],"incremental body coverage")
    require(b"--wfail" in bodies["proof-evidence/logs/"+label+"-build.log"],"warnings as errors")
    if b is g["full_fresh"]:
        require(b["fresh"] is True and path==REMOTE_RUN and plan["audits"]==spec["audits"],"fresh root scope")
        require(plan["action"]==spec["action"] and set(plan["roots"])==rootset,"fresh action")
        require(summary["status"]=="strict-roots-passed-review-required" and b["command"][-1]=="--fresh","fresh outcome")
        for n in ("strict-results.json","strict-inherited.json","logs/fresh-driver.log"): need(p+n)
    else:
        require(b["fresh"] is False and plan["audits"]==[] and "--fresh" not in b["command"],"incremental scope")
        require(summary["status"]=="incremental-build-passed","incremental success")
    exact_command=["/usr/bin/python3","tools/lean/local_ci.py","--cache-dir","/home/runner/work/_temp/identity-cache-aa863/cache","--state",REMOTE_OUTPUT+"/state","build","--plan",REMOTE_OUTPUT+"/plans/"+label+".json","--jobs","1","--memory-mib","6000"]+(["--fresh"] if b["fresh"] else [])
    require(b["command"]==exact_command,"exact unchanged common invocation: "+label)
    commons.append({"name":label,"run":match.group(1),"roots":b["roots"],"fresh":b["fresh"],"summary_sha256":sha(bodies[p+"summary.json"])})
require(len(commons)==27 and sum(not r["fresh"] for r in commons)==26,"all common runs")
plan=js(bodies[ARCHIVE_RUN+"plan.json"]); summary=js(bodies[ARCHIVE_RUN+"summary.json"])
results=js(bodies[ARCHIVE_RUN+"strict-results.json"]); inherited=js(bodies[ARCHIVE_RUN+"strict-inherited.json"])
require(results["acceptance"]=="compiler-results-only-independent-audit-review-required" and results["audits"]==spec["audits"],"strict acceptance")
require(inherited["inputs_stable"] is True and set(inherited["owned_roots"])==rootset and len(inherited["owned_roots"])==16,"strict namespace")
borrowed=inherited["borrowed"]; owned_stems={m.replace(".","/") for m in roots}
for p,row in borrowed.items():
    require(p.startswith(REMOTE_RUN+"/strict/"),"borrowed path outside namespace")
    rel=p[len(REMOTE_RUN+"/strict/"):]
    require(not any(rel.startswith(stem+".") for stem in owned_stems),"borrowed owned artifact")
    require(re.fullmatch("[0-9a-f]{64}",row["sha256"]) is not None and row["source"].startswith(REMOTE_SOURCE+"/.lake/"),"borrowed provenance")
records={r["module"]:r for r in results["records"]}
require(len(records)==len(results["records"])==16 and set(records)==rootset,"strict exact root coverage")
imports_seen={}; imported_counts=Counter(); strict_recs=[]
for m,row in records.items():
    stem=m.replace(".","/")
    require(row["status"]=="passed" and type(row["exit_code"]) is int and row["exit_code"]==0 and row["inputs_stable"] is True,"strict pass")
    require(row["source_sha256"]==g["source_sha256"][m],"strict source")
    command=row["compiler_command"]
    args=["-DwarningAsError=true","-j1","-M6000","-o",REMOTE_RUN+"/strict/"+stem+".olean","-i",REMOTE_RUN+"/strict/"+stem+".ilean",REMOTE_SOURCE+"/"+stem+".lean"]
    require(command[1:]==args and row["command"][1:]==args,"strict compiler args: "+m)
    require(command[0]=="/home/runner/work/_temp/identity-aa863-toolchain/lean-4.36.0-linux/bin/lean","real compiler path")
    require(row["command"][0]==REMOTE_OUTPUT+"/state/toolchains/"+c["abi_key"]+"/bin/lean","gate path")
    require(row["compiler_sha256"]==c["compiler_sha256"],"strict compiler hash")
    log=ARCHIVE_RUN+"logs/"+m+".log"; need(log,row["log_sha256"])
    require(not re.search(rb"(?m)^(?:error:|warning:)|:\d+:\d+: (?:error|warning):",bodies[log]),"strict log warning/error")
    require(set(row["outputs_sha256"])=={"strict/"+stem+f for f in FACETS},"six strict outputs")
    for rel,h in row["outputs_sha256"].items():
        require(entries[ARCHIVE_RUN+rel]["sha256"]==h,"strict output hash")
    require(isinstance(row["imports_sha256"],dict) and row["imports_sha256"],"import fingerprints")
    for p,h in row["imports_sha256"].items():
        require(re.fullmatch("[0-9a-f]{64}",h) is not None,"import hash")
        if p in imports_seen: require(imports_seen[p]==h,"inconsistent input fingerprint")
        imports_seen[p]=h
        if p in borrowed:
            require(borrowed[p]["sha256"]==h,"borrowed direct import hash")
            imported_counts["borrowed_direct_occurrences"]+=1
        elif p.startswith(REMOTE_RUN+"/strict/"):
            n=ARCHIVE_RUN+p[len(REMOTE_RUN+"/"):]
            require(n in native_names and entries[n]["sha256"]==h,"fresh owned direct import hash")
            imported_counts["fresh_owned_direct_occurrences"]+=1
        elif p.startswith(REMOTE_SOURCE+"/.lake/packages/TauCeti/.lake/build/lib/lean/TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Family."):
            package_module="TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family"
            require(package_module in c["modules"][m]["imports"],"unrecorded direct package import")
            package_stem=REMOTE_SOURCE+"/.lake/packages/TauCeti/.lake/build/lib/lean/"+package_module.replace(".","/")
            require(p in {package_stem+f for f in FACETS+tuple(f+".hash" for f in FACETS)+(".trace",)},"unexpected package facet")
            imported_counts["pinned_package_direct_occurrences"]+=1
        else:
            require(p.startswith("/home/runner/work/_temp/identity-aa863-toolchain/lean-4.36.0-linux/lib/lean/"),"unexpected external input path")
            imported_counts["toolchain_direct_occurrences"]+=1
    strict_recs.append({"module":m,"source_sha256":row["source_sha256"],"log_sha256":row["log_sha256"],"outputs":row["outputs_sha256"],"direct_import_fingerprints":len(row["imports_sha256"])})
# Mechanically reconcile all actual Audit records with committed inventory and engine.
parser_spec=importlib.util.spec_from_file_location("existing_audit_parser",REPO/"tools/lean/continuation_limit_uniqueness_audit_268b.py")
helper=importlib.util.module_from_spec(parser_spec);parser_spec.loader.exec_module(helper)
owners={r["module"]:r for r in inventory["origins"]}
required={r["name"]:(r["module"],r["kind"]) for r in inventory["required_public"]}
contracts=set(inventory["expanded_definitions"])
require(len(owners)==15 and set(owners)==set(spec["roots"]),"origin inventory")
require(len(required)==len(inventory["required_public"])==81,"public inventory")
require(Counter(k for o,k in required.values())=={"theorem":66,"definition":11,"inductive":2,"constructor":2},"public kinds")
require(len(contracts)==len(inventory["expanded_definitions"])==11 and contracts=={n for n,(o,k) in required.items() if k=="definition"},"body inventory")
for owner,row in owners.items():
    require(row["path"]==owner.replace(".","/")+".lean" and row["sha256"]==sha(source_bytes[owner]),"origin source")
    source=helper.strip_comments_and_strings(source_bytes[owner].decode())
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|partial)\b",source),"prohibited implementation token")
    stack=[]; declared={}
    for line in source.splitlines():
        scope=re.match(r"\s*(namespace|section)(?:\s+([\w.]+))?",line)
        if scope: stack.append((scope[1],scope[2] or ""));continue
        if re.match(r"\s*end(?:\s|$)",line): require(bool(stack),"scope close");stack.pop();continue
        head=re.match(r"\s*(?:@\[[^\]]+\]\s*)*(?:(public|protected|noncomputable|nonrec)\s+)*(def|theorem|structure)\s+([\w.]+)",line)
        if head:
            name=".".join(n for k,n in stack if k=="namespace")+"."+head[3]
            kind={"def":"definition","theorem":"theorem","structure":"inductive"}[head[2]]
            require(name not in declared,"source duplicate");declared[name]=(owner,kind)
            if kind=="inductive":declared[name+".mk"]=(owner,"constructor")
    require(declared=={n:v for n,v in required.items() if v[0]==owner},"source public inventory: "+owner)
audit_source=source_bytes[PREFIX+"Audit"].decode()
declared=re.findall(r'\(\x60([^\x60]+), \x60([^\x60]+), "(theorem|definition|inductive|constructor)"\)',audit_source)
require(len(declared)==81 and {n:(o,k) for n,o,k in declared}==required,"Audit source array")
audit_name=ARCHIVE_RUN+"logs/"+PREFIX+"Audit.log"
audit=bodies[audit_name].decode()
rows={k:[] for k in ("PUBLIC","CONTRACT","AXIOMS","ORIGIN","TOTAL")}
pattern=re.compile(r"\bRELATIVE_IDENTITY_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL)\s+(\{.*\})\s*$")
for i,line in enumerate(audit.splitlines(),1):
    require(not re.search(r"(^error:|:\d+:\d+: error:)",line) and "declaration uses 'sorry'" not in line,"audit diagnostics")
    if "RELATIVE_IDENTITY_" not in line:continue
    match=pattern.search(line); require(match is not None,"malformed marker at "+str(i))
    row=js(match[2]);require(isinstance(row,dict),"nonobject audit");rows[match[1]].append(row)
require(len(rows["TOTAL"])==1,"completed total")
public=helper.index_rows(rows["PUBLIC"],"name","PUBLIC")
bodies_audit=helper.index_rows(rows["CONTRACT"],"name","CONTRACT")
decls=helper.index_rows(rows["AXIOMS"],"name","AXIOMS")
origins=helper.index_rows(rows["ORIGIN"],"module","ORIGIN")
require(set(public)==set(required) and set(bodies_audit)==contracts and set(origins)==set(owners) and set(required)<=set(decls),"actual coverage")
for n,r in decls.items():
    require(r["module"] in owners and r["kind"] in helper.KINDS,"actual origin/kind")
    for field in ("private","exported","required_public"):helper.boolean(r,field,n)
    require(r["required_public"]==(n in required),"required marker")
    helper.natural(r,"type_fingerprint",n)
    require(helper.strings(r,"axioms",n)<=ALLOWED,"nonstandard recursive axiom")
for n,(owner,kind) in required.items():
    r,a=public[n],decls[n]
    require(r["module"]==a["module"]==owner and r["kind"]==a["kind"]==kind,"public ownership")
    require(a["exported"] and not a["private"],"public visibility")
    require(helper.natural(r,"type_fingerprint",n)==a["type_fingerprint"],"type fingerprints")
    helper.strings(r,"level_parameters",n);helper.complete_text(r,"type",n)
for n,r in bodies_audit.items():
    require(r["module"]==required[n][0],"body owner")
    helper.natural(r,"body_fingerprint",n);helper.complete_text(r,"body",n)
def check_summary(row,actual,heads,label):
    kinds=Counter(k for o,k in heads.values())
    expected={"declarations":len(actual),"private":sum(r["private"] for r in actual),"exported":sum(r["exported"] for r in actual),"required_public":len(heads),"required_theorems":kinds["theorem"],"required_definitions":kinds["definition"],"required_inductives":kinds["inductive"]}
    helper.check_counts(row,expected,label)
    require(helper.strings(row,"distinct_axioms",label)==set().union(*(set(r["axioms"]) for r in actual)),"axiom summary")
for owner,row in origins.items():
    actual=[r for r in decls.values() if r["module"]==owner]
    require(bool(actual),"empty origin")
    check_summary(row,actual,{n:v for n,v in required.items() if v[0]==owner},owner)
total=rows["TOTAL"][0];check_summary(total,list(decls.values()),required,"TOTAL")
require(helper.natural(total,"modules","TOTAL")==15 and helper.strings(total,"allowed_axioms","TOTAL")==ALLOWED,"total scope")
require(len(decls)==653,"observed declaration count")
# Authenticated original-path runtime verifier output and command; not a local replay.
rv=g["runtime_verifier"]
require(rv["exit_code"]==0 and rv["independent_acceptance"] is False,"runtime boundary")
need("proof-evidence/runtime-verifier.json",rv["output_sha256"]);need("proof-evidence/runtime-verifier.log",rv["log_sha256"])
require(bodies["proof-evidence/runtime-verifier.json"]==bodies["proof-evidence/runtime-verifier.log"],"runtime complete output")
expected_command=["/usr/bin/python3",REMOTE_SOURCE+"/"+c["proof"]["runtime_verifier"],"--repo",REMOTE_SOURCE,"--run",REMOTE_RUN,"--source-commit",SOURCE,"--output",REMOTE_OUTPUT+"/runtime-verifier.json"]
require(rv["command"]==expected_command,"original-path runtime command")
rt=js(bodies["proof-evidence/runtime-verifier.json"])
expected_helpers={p:sha((REPO/p).read_bytes()) for p in ("tools/lean/ci.py","tools/lean/local_ci.py","tools/lean/lean_gate.py","tools/lean/continuation_limit_uniqueness_audit_268b.py",c["proof"]["contribution"],"docs/validation/relative-identity-aa86/public-inventory.json")}
require(rt["verification_helpers_sha256"]==expected_helpers,"runtime helper identities")
for k,v in {"status":"compiler-evidence-and-audit-transcript-checked","source_commit":SOURCE,"run":REMOTE_RUN,"fresh_roots":16,"verified_output_facets":96,"origins":15,"required_public":81,"expanded_definitions":11,"actual_origin_declarations":len(decls),"observed_axioms":sorted(ALLOWED),"audit_log_sha256":sha(bodies[audit_name]),"action_remains_open":True,"producer_adoption_in_source":True,"selected_local_packet_contract_review_required":True}.items():
    require(rt[k]==v,"runtime reconciliation: "+k)
require(len(needed)==210,"complete required bodies")
report={"review":"independent-mechanical-archive-receipt-audit-check","source_commit":SOURCE,"artifact_id":16397803649,"artifact_zip_bytes":19134955,"artifact_zip_sha256":"59e5e6c4b6f220a2ff718c59e97905f798b4a5a217144ac2bf75941f1b360245","members":len(entries),"expanded_bytes":75655586,"transport_bound_note":"Direct complete review uses the exact observed 311-member/75,655,586-byte archive bound and the production verifier's six owned native facets; the old 64MiB reader limit is not asserted to have passed.","utf8_full_bodies":len(bodies),"hash_only_donor_maps":1,"native_output_facets":96,"source_blob_sha256_and_import_bindings":80,"all_source_and_verifier_config_inputs":90,"guard_sha256":sha(bodies["proof-evidence/guard.json"]),"no_build_probes":27,"dependency_targets":64,"owned_incremental_passes":15,"incremental_common_runs":26,"fresh_common_run":RUN_ID,"fresh_roots":16,"strict_output_facets":96,"borrowed_dependency_metadata_entries":len(borrowed),"borrowed_owned_entries":0,"distinct_direct_import_fingerprints":len(imports_seen),"direct_import_occurrences":dict(imported_counts),"full_required_bodies":len(needed),"fresh_elapsed_seconds":summary["elapsed_seconds"],"audit_log_bytes":len(bodies[audit_name]),"audit_log_sha256":sha(bodies[audit_name]),"actual_declarations":len(decls),"actual_kinds":dict(Counter(r["kind"] for r in decls.values())),"actual_private":total["private"],"actual_exported":total["exported"],"required_public_heads":81,"required_public_kinds":dict(Counter(k for o,k in required.values())),"expanded_definitions":11,"origins":15,"observed_recursive_axioms":sorted(ALLOWED),"audit_rows":{k:len(v) for k,v in rows.items()},"runtime_verifier_sha256":sha(bodies["proof-evidence/runtime-verifier.json"]),"runtime_original_path_exit":0,"runtime_reexecuted_locally":False,"external_native_cache_or_toolchain_downloaded":False,"external_import_bytes_basis":"Unchanged authenticated original-path runtime verifier rehashed real compiler, gate and direct imported dependency bytes on the runner; this independent archive review checks every owned output facet and reconciles all archived import fingerprints/provenance, without locally retrieving external native artifacts.","mechanical_verification":"passed","mathematical_contract_acceptance":"separate paper/root review pending","final_producer_status":"pending separate final run/status packet","blueprint_status_changed":False}
(HERE/"independent-v14-mechanical-review.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
(HERE/"independent-v14-member-manifest.json").write_text(json.dumps(entries,indent=2,sort_keys=True)+"\n")
(HERE/"independent-v14-required-bodies.json").write_text(json.dumps(needed,indent=2,sort_keys=True)+"\n")
(HERE/"independent-v14-strict-receipts.json").write_text(json.dumps(strict_recs,indent=2,sort_keys=True)+"\n")
(HERE/"independent-v14-audit-origins.json").write_text(json.dumps(list(origins.values()),indent=2,sort_keys=True)+"\n")
print(json.dumps(report,indent=2,sort_keys=True))
