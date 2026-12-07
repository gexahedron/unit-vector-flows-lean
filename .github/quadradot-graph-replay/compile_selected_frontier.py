from pathlib import Path
import concurrent.futures as cf, hashlib, json, os, shutil, subprocess, sys, time, zipfile
t=Path(__file__).parent
repo=t/'proof-source'
base=t/'authenticated-project-parts'
out=base  # Lean resolves each root module to exactly one package directory.
logs=t/'strict-logs'
out.mkdir(exist_ok=True)
logs.mkdir(exist_ok=True)
packages=repo/'.lake/packages'
pkg_dirs=[p.relative_to(packages).name for p in packages.iterdir() if (p/'.lake/build/lib/lean').is_dir()]
pkg_dirs.sort()
pmap={'TauCeti':'TauCeti','Mathlib':'mathlib','Aesop':'aesop','Batteries':'batteries','ImportGraph':'importGraph','ProofWidgets':'proofwidgets','Qq':'Qq','Plausible':'plausible','LeanSearchClient':'LeanSearchClient','Cli':'Cli'}
lean=t/'lean-4.36.0-linux/bin/lean'
g=json.loads((t/'selected-graph-new-closure.json').read_text())
proof_order=g['order']
roots=sys.argv[1:] or g['roots']
def ensure(mod):
 if mod.startswith('JainFirst.') and mod not in g['imports']:
  f=repo/(mod.replace('.','/')+'.lean')
  if not f.is_file(): raise FileNotFoundError(f)
  p=subprocess.run([lean,'--run',t/'ImportHeaders.lean'],input=str(f)+'\n',text=True,capture_output=True)
  if p.returncode: raise RuntimeError(f'{mod} import-header parse failed: {p.stdout} {p.stderr}')
  result=json.loads(p.stdout)
  assert result['ok'],p.stdout
  g['imports'][mod]=result['imports']
  for d in result['imports']:ensure(d)
  proof_order.append(mod)
for m in roots:ensure(m)
needed=set()
def need(m):
 if m in needed: return
 needed.add(m)
 for d in g['imports'].get(m,[]): need(d)
for r in roots:need(r)
order=[m for m in proof_order if m in needed]
retained=set(json.loads((t/'restored-project-receipts.json').read_text())['artifacts'])
with zipfile.ZipFile(t/'selected-broken-weights-evidence-47800117891.zip') as e:
 inventory=json.loads(e.read('ci-bootstrap/external-artifacts.json'))
def sha(f):
 with f.open('rb') as r: return hashlib.file_digest(r,'sha256').hexdigest()
suffixes=('.olean','.olean.private','.olean.server','.ilean','.ir','.ir.sig')
external=set(order)-{m for m in order if m.startswith('JainFirst.')}
missing=[];diff=[]; verified=0
for mod in sorted(external):
 d=pmap[mod.split('.')[0]]
 part=mod.replace('.','/')
 pack=packages/d
 fs=pack/'.lake/build/lib/lean'/part
 src=pack/(part+'.lean')
 expected=inventory.get(mod)
 if not Path(str(fs)+'.olean').is_file():missing.append(mod);continue
 if expected is None:
  proof=t/'fresh-external-countably-compact.sha256'
  if mod=='Mathlib.Topology.Compactness.CountablyCompact' and proof.is_file():
   lines=dict((name,h) for h,name in (r.split(None,1) for r in proof.read_text().splitlines()))
   fresh=t/'fresh-external'/part
   if lines.get(part+'.lean')==sha(src) and all(sha(Path(str(fresh)+s))==lines.get(str(fresh)+s) for s in suffixes):
    for suffix in suffixes:
     source=Path(str(fresh)+suffix)
     target=Path(str(fs)+suffix)
     if sha(target)!=sha(source):
      tmp=target.with_name(target.name+'.fresh-tmp')
      shutil.copyfile(source,tmp)
      tmp.replace(target)
    verified+=1
    continue
  diff.append((mod,'no historical inventory'));continue
 if sha(src)!=expected['source_sha256']:diff.append((mod,'source'));continue
 for suf in suffixes:
  f=Path(str(fs)+suf)
  rec=expected['artifacts'].get(suf)
  if rec and (not f.is_file() or f.stat().st_size!=rec['bytes'] or sha(f)!=rec['sha256']):
   diff.append((mod,suf));break
 else: verified+=1
(t/'selected-external-check.json').write_text(json.dumps({'verified':verified,'missing':missing,'diff':diff},indent=2))
print('EXTERNAL',verified,'missing',len(missing),'diff',len(diff),flush=True)
if missing or diff: sys.exit(3)
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(map(str,[out,*[packages/d/'.lake/build/lib/lean' for d in pkg_dirs]]))
modules=[m for m in order if m.startswith('JainFirst.') and m not in retained]
done=needed-set(modules)
starting=int(os.environ.get('JAIN_REPLAY_BASE_MEMORY','3500'))
larger=int(os.environ.get('JAIN_REPLAY_MEMORY_RETRY','6200'))
assert 3000<=starting<larger<=10000
def compile(m, memory=starting):
 assert m not in retained
 part=m.replace('.','/')
 f=repo/(part+'.lean')
 d=out/part
 d.parent.mkdir(parents=True,exist_ok=True)
 inputs={str(f):sha(f)}
 for dm in g['imports'][m]:
  if dm.startswith('JainFirst.'):
   dp=dm.replace('.','/')
   q=(base if dm in retained else out)/dp
   for suf in suffixes:
    k=Path(str(q)+suf)
    inputs[str(k)]=sha(k)
 receipt=logs/(m+'.json')
 if receipt.is_file():
  previous=json.loads(receipt.read_text())
  if previous['inputs']==inputs and all(Path(k).is_file() and sha(Path(k))==v for k,v in previous['outputs'].items()):
   return True
 cmd=[str(lean),'-j1',f'-M{memory}','-DwarningAsError=true','-o',str(d)+'.olean','-i',str(d)+'.ilean',str(f)]
 beg=time.monotonic()
 with (logs/(m+'.log')).open('wb') as log:
  p=subprocess.run(cmd,cwd=repo,env=env,stdout=log,stderr=subprocess.STDOUT)
 if p.returncode:
  msg=(logs/(m+'.log')).read_text(errors='replace')
  if memory==starting and ('memory consumption' in msg or 'memory_exception' in msg):
   (logs/(m+'.memory-first.log')).write_text(msg)
   print('DEFER memory',m,'seconds',round(time.monotonic()-beg,2),flush=True)
   return 'memory'
  print('FAIL',m,'memory',memory,'seconds',round(time.monotonic()-beg,2),flush=True)
  return False
 assert all(sha(Path(k))==v for k,v in inputs.items())
 outputs={str(d)+s:sha(Path(str(d)+s)) for s in suffixes}
 receipt.write_text(json.dumps(dict(inputs=inputs,outputs=outputs,command=cmd,seconds=time.monotonic()-beg),indent=2))
 print('PASS',m,'seconds',round(time.monotonic()-beg,2),flush=True)
 return True
print('FRESH',len(modules),'retained in closure',len(retained & needed),flush=True)
workers=int(os.environ.get('JAIN_REPLAY_JOBS','2'))
assert 1<=workers<=4
with cf.ThreadPoolExecutor(max_workers=workers) as pool:
 running={}; failed=[]; deferred=[]
 while modules or running or deferred:
  if not running and deferred:
   m=deferred.pop(0)
   print('RETRY at larger threshold',m,larger,flush=True)
   if compile(m,larger) is True:done.add(m)
   else:failed.append(m)
   continue
  for m in modules.copy():
   if len(running)>=workers or deferred:break
   if set(g['imports'][m])<=done:
    modules.remove(m);running[pool.submit(compile,m)]=m
  if not running:break
  fs,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
  for fut in fs:
   m=running.pop(fut);result=fut.result()
   if result is True:done.add(m)
   elif result=='memory':deferred.append(m)
   else:failed.append(m)
 print('UNBUILT',modules,'FAILED',failed,flush=True)
 sys.exit(bool(modules or failed))
