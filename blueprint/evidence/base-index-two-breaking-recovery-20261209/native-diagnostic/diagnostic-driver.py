import json, os, re, shutil, subprocess, time, hashlib
from pathlib import Path
repo=Path.cwd().resolve()
assert repo==Path('/Users/n.ulyanov/.codex/worktrees/base-index-two-breaking-20261209/unit-vector-flows-lean')
state=repo/'.lean-ci/native-iteration'
(state/'logs').mkdir(parents=True,exist_ok=True)
built=repo/'.lake/build/lib/lean'
plan=json.loads((repo/'.lean-ci/plan.json').read_text())
owned=plan['roots']
seen=set(); ordered=[]
IMPORT=re.compile(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?(JainFirst(?:\.[A-Za-z0-9_\x27]+)*)\b")
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def visit(module):
 if module in seen:return
 seen.add(module);path=repo.joinpath(*module.split('.')).with_suffix('.lean')
 if not path.is_file():raise ValueError('Missing source '+module)
 for dep in IMPORT.findall(path.read_text()):visit(dep)
 if module in owned or not built.joinpath(*module.split('.')).with_suffix('.olean').is_file():ordered.append(module)
for module in owned:visit(module)
compiler=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin/lean'
for module in owned:
 stem=built.joinpath(*module.split('.'))
 if list(stem.parent.glob(stem.name+'.*')):raise ValueError('Owned output preexists '+module)
print(json.dumps({'project_closure':len(seen),'module_count':len(ordered),'ordered_modules':ordered,'compiler_sha256':digest(compiler),'acceptance':'native-iteration-only-unqualified-inherited-basis'}),flush=True)
records=[]
for module in ordered:
 source=repo.joinpath(*module.split('.')).with_suffix('.lean');destination=built.joinpath(*module.split('.'));destination.parent.mkdir(parents=True,exist_ok=True)
 command=[str(compiler),'-DwarningAsError=true','-j1','-M10000','-o',str(destination.with_suffix('.olean')),'-i',str(destination.with_suffix('.ilean')),str(source)]
 deps=subprocess.check_output([str(compiler),'--deps',str(source)],text=True).splitlines()
 inputs={}
 for dep in deps:
  q=Path(dep);q=q if q.is_absolute() else repo/q
  for part in q.parent.glob(q.stem+'.*') if q.suffix=='.olean' else [q]:
   if part.is_file():inputs[str(part)]=digest(part)
 sourcehash=digest(source);log=state/'logs'/(module+'.log');start=time.time();print('START '+module,flush=True)
 with log.open('wb') as stream:result=subprocess.run(command,cwd=repo,stdout=stream,stderr=subprocess.STDOUT)
 stable=digest(source)==sourcehash and all(Path(q).is_file() and digest(q)==h for q,h in inputs.items())
 row={'module':module,'exit_code':result.returncode,'inputs_stable':stable,'status':'passed' if result.returncode==0 and stable else 'failed','elapsed_seconds':time.time()-start,'log':str(log),'log_sha256':digest(log),'command':command,'source_sha256':sourcehash,'imports_sha256':inputs,'outputs_sha256':{str(q):digest(q) for q in destination.parent.glob(destination.name+'.*') if q.is_file()},'acceptance':'native-iteration-only-unqualified-inherited-basis'}
 records.append(row);(state/'results.json').write_text(json.dumps({'owned_roots':owned,'ordered_modules':ordered,'records':records,'remaining_roots':ordered[len(records):],'acceptance':'native-iteration-only-unqualified-inherited-basis'},indent=2)+'\n')
 print('END '+module+' status='+row['status']+' seconds='+str(round(row['elapsed_seconds'],2)),flush=True)
 if row['status']!='passed':print(log.read_text(errors='replace')[-24000:],flush=True);raise SystemExit(1)
