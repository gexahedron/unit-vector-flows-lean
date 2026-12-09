#!/usr/bin/env python3
"""Exact import-only diagnostic under the agreed common one-worker slot."""
import fcntl,hashlib,json,os,pathlib,subprocess,sys,time
sys.path.insert(0,'/home/agent/jain-1d3d/build')
import qualified_build as q
B=q.BUILD
source=B/'diagnostics/FiniteHAnalyticLoopImports.lean'
run=B/'diagnostics'/('import-probe-'+str(time.time_ns()))
run.mkdir(parents=True)

def oom_count():
 return next((int(s.split()[1]) for s in pathlib.Path('/proc/vmstat').read_text().splitlines() if s.startswith('oom_kill ')),None)

with (B/'compile.lock').open('a') as private:
 fcntl.flock(private,fcntl.LOCK_EX|fcntl.LOCK_NB)
 q.SHARED_SLOTS.mkdir(parents=True,exist_ok=True)
 active={'phase':'waiting-for-shared-slot','run':str(run),'shared_slot':str(q.SHARED_SLOTS/'0'),'created_unix':time.time()}
 q.write(B/'import-probe-active.json',active)
 with (q.SHARED_SLOTS/'0').open('a') as shared:
  fcntl.flock(shared,fcntl.LOCK_EX)
  before_environment=q.resource_environment()
  assert q.sha(q.LEAN)==q.COMPILER_SHA
  direct=q.imports(source)
  for m in direct:
   if not m.startswith('JainFirst.'):continue
   receipt=json.loads((B/'receipts'/(m+'.json')).read_bytes())
   assert receipt['status']=='passed' and receipt['exit_code']==0 and receipt['inputs_stable'],m
   assert q.sha(q.source(m))==receipt['source_sha256'],m
   for p,h in receipt['outputs_sha256'].items():assert q.sha(p)==h,p
  env=os.environ.copy();env['PATH']=str(q.RUNTIME/'bin')+os.pathsep+env.get('PATH','')
  env['LEAN_PATH']=str(q.NS)
  env['LEAN_SRC_PATH']=os.pathsep.join([str(q.REPO),*[str(q.PACKAGES/p) for p in q.PREFIX.values()],str(q.RUNTIME/'src/lean')])
  command=[str(q.LEAN),'-Dprofiler=true','-DwarningAsError=true','-j1','-M3500',str(source)]
  started=time.time();before=oom_count();source_hash=q.sha(source)
  active.update(phase='running',started_unix=started,source_sha256=source_hash,command=command,
                driver_resource_environment=before_environment,oom_kill_before=before)
  log=run/'compiler.log'
  with log.open('w') as stream:
   process=subprocess.Popen(command,cwd=q.REPO,env=env,stdout=stream,stderr=subprocess.STDOUT)
   try:
    while process.poll() is None:
     active['process']=q.process_observation(process,started)
     q.write(B/'import-probe-active.json',active)
     time.sleep(2)
    code=process.wait()
   except BaseException:
    process.terminate()
    try:process.wait(timeout=5)
    except subprocess.TimeoutExpired:process.kill();process.wait()
    active['phase']='interrupted';q.write(B/'import-probe-active.json',active)
    raise
  result={**active,'phase':'finished','exit_code':code,'elapsed_seconds':time.time()-started,
          'oom_kill_after':oom_count(),'log_sha256':q.sha(log),'source_stable':q.sha(source)==source_hash,
          'scope':'import-only resource diagnostic; no owned theorem or audit acceptance',
          'marker_seen':'JAIN_1D3D_FINITE_H_ANALYTIC_LOOP_IMPORTS_COMPLETE' in log.read_text()}
  q.write(run/'result.json',result);q.write(B/'import-probe-active.json',result)
  print(json.dumps(result,indent=2),flush=True)
  raise SystemExit(code if code>=0 else 128-code)
