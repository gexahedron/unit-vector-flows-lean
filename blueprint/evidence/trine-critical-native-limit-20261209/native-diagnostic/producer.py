import hashlib,json,os,re,shutil,subprocess,time
from pathlib import Path
repo=Path.cwd().resolve()
assert repo==Path('/Users/n.ulyanov/.codex/worktrees/trine-critical-native-limit-20261209/unit-vector-flows-lean')
state=repo/'.lean-ci/native-diagnostic';(state/'logs').mkdir(parents=True,exist_ok=True)
built=repo/'.lake/build/lib/lean';contribution=json.loads((repo/'ci/lean/contributions/trine-critical-native-limit-20261209.json').read_text()); plan={'roots':contribution['roots']+contribution['audits']}; owned=set(plan['roots'])
seen=set();ordered=[]; rx=re.compile(r'(?m)^\s*(?:(?:public|private|meta)\s+)?import\s+(?:all\s+)?(JainFirst(?:\.[A-Za-z0-9_\x27]+)*)\b')
def visit(module):
 if module in seen:return
 seen.add(module);source=repo.joinpath(*module.split('.')).with_suffix('.lean')
 if not source.is_file():raise ValueError('Missing source '+module)
 for dep in rx.findall(source.read_text()):visit(dep)
 if module in owned or not built.joinpath(*module.split('.')).with_suffix('.olean').is_file():ordered.append(module)
for m in plan['roots']:visit(m)
(state/'order.json').write_text(json.dumps({'project_closure_modules':len(seen),'ordered_modules':ordered,'owned_roots':sorted(owned)},indent=2)+'\n')
print('ORDER '+str(len(ordered))+' modules / '+str(len(seen))+' closure',flush=True)
if '--plan-only' in __import__('sys').argv: raise SystemExit(0)
env=os.environ.copy();env['LEAN_PATH']=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=repo,text=True).strip()
compiler=Path(subprocess.check_output(['lean','--print-prefix'],cwd=repo,text=True).strip())/'bin/lean'
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
compiler_sha=digest(compiler);records=[]
prior={}
if '--resume' in __import__('sys').argv and (state/'summary.json').is_file():
 prior={r['module']:r for r in json.loads((state/'summary.json').read_text())['records']}
resuming=True
for m in ordered:
 source=repo.joinpath(*m.split('.')).with_suffix('.lean');before=digest(source)
 if resuming and m in prior:
  r=prior[m]
  if r['exit_code']==0 and r['source_sha256']==before and r['compiler_sha256']==compiler_sha and all((repo/p).is_file() and digest(repo/p)==h for p,h in r['outputs_sha256'].items()):
   records.append(r);print('PREVIOUS SAME-SOURCE PASS '+m,flush=True);continue
 resuming=False
 destination=built.joinpath(*m.split('.'));destination.parent.mkdir(parents=True,exist_ok=True)
 log=state/'logs'/(m+'.log');cmd=[str(compiler),'-DwarningAsError=true','-j1','-M10000','-o',str(destination.with_suffix('.olean')),'-i',str(destination.with_suffix('.ilean')),str(source)]
 print('START '+m,flush=True);start=time.time()
 with log.open('wb') as stream:result=subprocess.run(cmd,cwd=repo,env=env,stdout=stream,stderr=subprocess.STDOUT)
 record={'module':m,'owned_root':m in owned,'source_sha256':before,'source_stable':before==digest(source),'compiler_sha256':compiler_sha,'command':cmd,'exit_code':result.returncode,'seconds':round(time.time()-start,3),'log_sha256':digest(log),'outputs_sha256':{str(p.relative_to(repo)):digest(p) for p in sorted(destination.parent.glob(destination.name+'.*')) if p.is_file()}}
 records.append(record)
 summary={'acceptance':'native-diagnostic-only; inherited private COW dependency basis UNQUALIFIED; authoritative fresh replay and independent artifact acceptance pending','source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip(),'toolchain':subprocess.check_output([str(compiler),'--version'],cwd=repo,text=True).strip(),'owned_roots':sorted(owned),'project_closure_modules':len(seen),'ordered_modules':ordered,'records':records,'remaining_modules':ordered[len(records):]}
 (state/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print('END '+m+' exit='+str(result.returncode)+' seconds='+str(record['seconds']),flush=True)
 if result.returncode or not record['source_stable']:
  print(log.read_text(errors='replace')[-16000:],flush=True);raise SystemExit(result.returncode or 1)
