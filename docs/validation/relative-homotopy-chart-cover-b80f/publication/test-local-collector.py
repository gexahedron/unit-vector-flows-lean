from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import shutil
import subprocess
import tarfile
import tempfile

def module(name,path):
 s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m

collector=module("local_collector",Path("/tmp/b80f-collect-local-evidence.py"))
fixtures=module("receiver_fixtures",Path("/tmp/b80f-push-receiver-96b4/test-hosted-receiver.py"))
real=Path("/workspace/library-files/jain-b80f-work/repo")
receiver=Path("/tmp/b80f-push-receiver-96b4/receive-hosted-checkpoint.py")
outcomes=[]
def reject(name,fn):
 try:fn()
 except (ValueError,OSError,KeyError) as e:
  outcomes.append({"case":name,"rejected":True,"reason":str(e)});return
 raise AssertionError(name+" accepted")

with tempfile.TemporaryDirectory(prefix="b80f-local-collector-test-") as d:
 root=Path(d);repo=root/"repo";repo.mkdir()
 f=fixtures.Fixture(root)
 (repo/".gitignore").write_text(".lean-ci/\n")
 for m in f.roots:
  p=repo/(m.replace(".","/")+".lean");p.parent.mkdir(parents=True,exist_ok=True);p.write_text(m+" source")
 for name in (*collector.CONTROLLERS,*collector.CONFIGS,collector.CONTRIBUTION):
  p=repo/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(real/name,p)
 env=os.environ.copy()
 env.update(GIT_AUTHOR_NAME="Synthetic collector test",GIT_AUTHOR_EMAIL="collector-test@example.invalid",
            GIT_COMMITTER_NAME="Synthetic collector test",GIT_COMMITTER_EMAIL="collector-test@example.invalid")
 subprocess.run(["git","init","-q"],cwd=repo,check=True,env=env)
 subprocess.run(["git","add","."],cwd=repo,check=True,env=env)
 subprocess.run(["git","commit","-qm","synthetic evidence fixture"],cwd=repo,check=True,env=env)
 source=subprocess.check_output(["git","rev-parse","HEAD"],cwd=repo,text=True).strip()
 f.plan["source_commit"]=source
 f.identity["compiler_sha256"]=collector.COMPILER_SHA
 f.identity["configuration"]={p:hashlib.sha256((repo/p).read_bytes()).hexdigest() for p in collector.CONFIGS}
 f.summary["acceptance"]="none"
 f.results["acceptance"]="compiler-results-only-independent-audit-review-required"
 f.inherited["acceptance"]="dependency-progress-only"
 for r in f.results["records"]:
  r["compiler_sha256"]=collector.COMPILER_SHA
  r["imports_sha256"]={"/synthetic/dependency.olean":"1"*64}
 for name,obj in (("plan.json",f.plan),("summary.json",f.summary),("strict-results.json",f.results),("strict-inherited.json",f.inherited)):
  f.files[f.prefix+"/"+name]=fixtures.encoded(obj)
 f.files[f.prefix+"/logs/incremental.log"]=b"synthetic complete incremental log\n"
 f.files[f.prefix+"/logs/fresh-driver.log"]=b"synthetic complete strict driver log\n"
 for path,data in f.files.items():
  if path.startswith("runs/"):
   p=repo/".lean-ci"/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
 run=repo/".lean-ci"/f.prefix
 original={p:p.read_bytes() for p in run.rglob("*") if p.is_file()}
 result=collector.collect(repo,run,source,receiver,root/"collected")
 manifest=json.loads((root/"collected/archive-manifest.json").read_text())
 with tarfile.open(root/"collected/owned-evidence.tar.gz","r:gz") as archive:
  for path,data in original.items():
   name="runs/"+run.name+"/"+path.relative_to(run).as_posix()
   assert archive.extractfile(name).read()==data
 assert all(p.read_bytes()==data for p,data in original.items())
 assert result["verified_files"]==104 and manifest["owned_fresh_facets"]==66
 outcomes.append({"case":"complete synthetic original run preserved","verified_files":result["verified_files"],
                  "original_run_files":len(original),"owned_facets":66,"archive_bytes":result["archive_bytes"],
                  "source_commit":source,"all_original_bytes_unchanged":True})
 reject("existing output is preserved",lambda:collector.collect(repo,run,source,receiver,root/"collected"))
 reject("wrong explicitly reviewed source pin",lambda:collector.collect(repo,run,"0"*40,receiver,root/"wrong-source"))
 audit=run/("logs/"+fixtures.receiver.OWN_PREFIX+"Audit.log");body=audit.read_bytes();audit.write_bytes(body+b"corrupt")
 reject("changed complete audit log",lambda:collector.collect(repo,run,source,receiver,root/"bad-audit"));audit.write_bytes(body)
 facet=run/("strict/"+f.roots[0].replace(".","/")+".olean");body=facet.read_bytes();facet.write_bytes(body+b"corrupt")
 reject("changed fresh binary facet",lambda:collector.collect(repo,run,source,receiver,root/"bad-facet"));facet.write_bytes(body)
 extra=run/"strict/Foreign.olean";extra.write_bytes(b"foreign")
 reject("foreign or inherited binary in run",lambda:collector.collect(repo,run,source,receiver,root/"foreign"));extra.unlink()
 summary=run/"summary.json";body=summary.read_bytes();obj=json.loads(body);obj["status"]="running";summary.write_bytes(fixtures.encoded(obj))
 reject("incomplete gate cannot be collected",lambda:collector.collect(repo,run,source,receiver,root/"running"));summary.write_bytes(body)
 assert all(p.read_bytes()==data for p,data in original.items())
print(json.dumps({"scope":"Synthetic byte-preservation fixture only; no real gate, Lean, network, repository metadata publication or mathematical acceptance.","results":outcomes},indent=2))
