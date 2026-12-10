from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from collections import deque
import subprocess,os,hashlib,json,time
r=Path('/workspace/scratch/f3f967baf236/repo').resolve(); source='a28a9a0d9208e82a3b438a48ca3500458aa3a452'
lean=Path('/workspace/library-files/jain-6e96-recovery/runtime/lean-4.36.0-linux/bin/lean')
compiler_hash=hashlib.sha256(lean.read_bytes()).hexdigest();assert compiler_hash=='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
raw=subprocess.run(['git','-c','protocol.https.allow=never','ls-tree','-rz','--full-tree',source],cwd=r,check=True,capture_output=True).stdout
index={}
for row in raw.split(b'\0'):
 if not row:continue
 h,p=row.split(b'\t',1);mode,typ,sha=h.decode().split();index[p.decode()]={'mode':mode,'type':typ,'git_blob':sha}
packages=sorted((r/'.lake/packages').iterdir());env={k:v for k,v in os.environ.items() if k not in ['GITHUB_TOKEN','GH_TOKEN']}
env['LEAN_SRC_PATH']=os.pathsep.join(str(p) for p in [r,*packages]);env['LEAN_PATH']=os.pathsep.join(str(p) for p in [r/'.lake/build/lib/lean',*(x/'.lake/build/lib/lean' for x in packages)])
roots=['JainFirst/Unconditional/CylindricalContinuationEnergy/'+n+'.lean' for n in ['Core','Endpoints','PhysicalArea','PhysicalAreaRelative','PhysicalAreaSelected','Bounds','Paper','Audit']]
wanted={'JainFirst/Pairwise/NativeRelativeContinuationSectionMovingAttachment.lean','JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean'}
queue=deque(roots);queued=set(roots);records={};parents={p:None for p in roots};external=set();start=time.time()
def parse(p):
 raw=(r/p).read_bytes();git=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest();assert index[p]['type']=='blob' and git==index[p]['git_blob'],p
 v=subprocess.run([str(lean),'--src-deps',str(r/p)],cwd=r,env=env,capture_output=True,timeout=15);assert v.returncode==0,(p,v.stderr.decode(),v.stdout.decode());assert not v.stderr.strip(),(p,v.stderr.decode())
 local=[];outside=[]
 for name in v.stdout.decode().splitlines():
  if not name.strip():continue
  path=Path(name).resolve()
  if path.is_relative_to(r):
   rel=path.relative_to(r).as_posix();assert rel in index,('untracked dependency',p,rel);local.append(rel)
  else: outside.append(str(path))
 return p,{'path':p,'git_blob':git,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'project_imports':sorted(set(local)),'external_source_paths':sorted(set(outside)),'compiler_src_deps_stdout_sha256':hashlib.sha256(v.stdout).hexdigest()}
with ThreadPoolExecutor(max_workers=8) as pool:
 while queue:
  batch=[queue.popleft() for _ in range(min(64,len(queue)))]
  for p,record in pool.map(parse,batch):
   records[p]=record;external.update(record['external_source_paths'])
   for dep in record['project_imports']:
    if dep not in queued:queued.add(dep);queue.append(dep);parents[dep]=p
  if wanted & queued:break
  print(json.dumps({'processed':len(records),'pending':len(queue)}),flush=True)
hits=sorted(wanted & queued);chains={}
for hit in hits:
 chain=[];p=hit
 while p is not None:chain.append({'path':p,'git_blob':index[p]['git_blob']});p=parents[p]
 chains[hit]=chain[::-1]
report={'schema':'cylindrical-energy-accepted-native-source-dependency-closure/v1','accepted_proof_source_commit':source,'compiler_binary':str(lean),'compiler_sha256':compiler_hash,'parser':'actual accepted Lean4.36 --src-deps; no elaboration or output compilation','roots':roots,'complete':not queue,'visited_project_sources':len(records),'pending_project_sources':len(queue),'changed_paths':sorted(wanted),'changed_paths_reachable':hits,'chains':chains,'external_direct_source_boundaries':sorted(external),'records':[records[p] for p in sorted(records)],'elapsed_seconds':time.time()-start,'lean_compilation_performed':False,'cache_mutated':False}
out=Path('/tmp/cylindrical-energy-a28-native-closure.json');data=(json.dumps(report,indent=2,ensure_ascii=False)+'\n').encode();out.write_bytes(data)
print(json.dumps({'report':str(out),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'complete':report['complete'],'visited':len(records),'pending':len(queue),'hits':hits,'chains':chains,'elapsed_seconds':report['elapsed_seconds']},indent=2),flush=True)
