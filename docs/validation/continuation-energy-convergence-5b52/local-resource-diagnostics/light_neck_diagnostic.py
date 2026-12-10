#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,os,subprocess,time
import psutil
BASE=Path('/home/agent/jain-5b52/build');REPO=Path('/home/agent/jain-5b52/repo');RUNTIME=Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain');PACKAGES=Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
run=BASE/('light-neck-'+str(time.time_ns()));run.mkdir();source=REPO/'JainFirst/Unconditional/ContinuationEnergyConvergence/NeckLimit.lean';source_bytes=source.read_bytes();(run/'NeckLimit.lean').write_bytes(source_bytes)
sha=lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
namespace='/home/agent/jain-1d3d/build/namespace'
env=os.environ.copy();env.update(LEAN_PATH=namespace,LEAN_SRC_PATH=os.pathsep.join([str(REPO),*(str(p) for p in PACKAGES.iterdir() if p.is_dir()),str(RUNTIME/'src/lean')]),LEAN_SYSROOT=str(RUNTIME),JAIN_REAL_LEAN=str(RUNTIME/'bin/lean'),JAIN_LEAN_SLOTS='/home/agent/jain-shared-lean-slots',JAIN_LEAN_JOBS='1',JAIN_LEAN_MEMORY_MIB='1000',LEAN_NUM_THREADS='1')
command=['python3',str(REPO/'tools/lean/lean_gate.py'),'-DwarningAsError=true','-j1','-M1000','-o',str(run/'NeckLimit.olean'),'-i',str(run/'NeckLimit.ilean'),str(source)]
record={'source':str(source),'source_sha256':hashlib.sha256(source_bytes).hexdigest(),'compiler_sha256':sha(RUNTIME/'bin/lean'),'compiler_version':subprocess.check_output([str(RUNTIME/'bin/lean'),'--version'],text=True).strip(),'command':command,'borrowed_namespace':namespace,'qualification_reference':'/home/agent/jain-1d3d/build/qualification.json','qualification_sha256':'570f2cb42118ba3078ab1c72b850625baefdbc2b84ea31b22d548b6abcc28bf6','published_candidate':'e58a7372ba8207f6a18b2e17bbdec17e9fa917b8','acceptance':'resource diagnostic only; not a current full closure or mathematical acceptance'}
(run/'method.json').write_text(json.dumps(record,indent=2)+'\n');print('LIGHT '+str(run),flush=True);start=time.time();peak=0
with (run/'compiler.log').open('w') as log,(run/'resources.jsonl').open('w') as metrics:
 process=subprocess.Popen(command,cwd=REPO,env=env,stdout=log,stderr=subprocess.STDOUT)
 while process.poll() is None:
  try:
   children=psutil.Process(process.pid).children(recursive=True)
   rss=sum(p.memory_info().rss for p in children if p.is_running())
   peak=max(peak,rss);metrics.write(json.dumps({'elapsed_seconds':time.time()-start,'children_rss_bytes':rss,'children':[{ 'pid': p.pid, 'name': p.name(), 'rss': p.memory_info().rss, 'vms': p.memory_info().vms, 'cpu_user': p.cpu_times().user, 'cpu_system': p.cpu_times().system} for p in children if p.is_running()],'mem_available_bytes':psutil.virtual_memory().available})+'\n');metrics.flush()
  except (psutil.NoSuchProcess,psutil.AccessDenied):pass
  time.sleep(0.25)
record.update(exit_code=process.returncode,elapsed_seconds=time.time()-start,source_stable=sha(source)==record['source_sha256'],peak_child_rss_bytes=peak,log_sha256=sha(run/'compiler.log'))
record['outputs']={p.name:sha(p) for p in run.glob('NeckLimit.*') if p.suffix!='.lean'}
(run/'completion.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps({k:record[k] for k in ['exit_code','elapsed_seconds','source_stable','peak_child_rss_bytes','log_sha256']},indent=2),flush=True);print((run/'compiler.log').read_text(),flush=True)
