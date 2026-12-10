#!/usr/bin/env python3
"""One admitted Lean compiler with immutable-input receipt for this task."""
import argparse, json, os, pathlib, shutil, subprocess, sys, time
import qualify as q

def main():
    ap=argparse.ArgumentParser();ap.add_argument('module');ap.add_argument('--memory-mib',type=int,default=2500)
    args=ap.parse_args();module=args.module
    source=q.source(module);assert source.is_file()
    stem=q.NS/module.replace('.','/');stem.parent.mkdir(parents=True,exist_ok=True)
    assert not any(pathlib.Path(str(stem)+s).is_symlink() for s in q.SUFFIXES)
    env=dict(os.environ)
    env.update(PATH=str(q.RUNTIME/'bin')+os.pathsep+env.get('PATH',''),
      LEAN_PATH=str(q.NS),
      LEAN_SRC_PATH=os.pathsep.join([str(q.REPO),str(q.UPSTREAM),*[str(q.PACKAGES/p) for p in q.PREFIX.values()],str(q.RUNTIME/'src/lean')]),
      JAIN_REAL_LEAN=str(q.RUNTIME/'bin/lean'),JAIN_LEAN_SLOTS='/home/agent/jain-shared-lean-slots',
      JAIN_LEAN_JOBS='1',JAIN_LEAN_MEMORY_MIB=str(args.memory_mib))
    compiler=q.RUNTIME/'bin/lean';gate=q.REPO/'tools/lean/lean_gate.py'
    assert q.sha(compiler)==q.COMPILER
    package_root=q.REPO if source.is_relative_to(q.REPO) else q.UPSTREAM
    root_arguments=['-R',str(package_root)]
    dependencies=subprocess.check_output([str(compiler),*root_arguments,'--deps',str(source)],cwd=q.REPO,env=env,text=True).splitlines()
    def inventory():
        paths=set()
        for value in dependencies:
            path=pathlib.Path(value)
            if not path.is_absolute():path=q.REPO/path
            paths.add(path)
            if path.suffix=='.olean':paths.update(path.parent.glob(path.stem+'.*'))
        return {str(p):q.sha(p) for p in sorted(paths) if p.is_file()}
    before=inventory(); source_hash=q.sha(source); gate_hash=q.sha(gate)
    command=[sys.executable,str(gate),*root_arguments,'-DwarningAsError=true','-j1',f'-M{args.memory_mib}',
             '-o',str(stem)+'.olean','-i',str(stem)+'.ilean',str(source)]
    log=q.BUILD/'logs'/(module+'.log');log.parent.mkdir(exist_ok=True)
    receipt=q.BUILD/'receipts'/(module+'.json')
    if receipt.is_file() or log.is_file():
        history=q.BUILD/'history'/str(time.time_ns());history.mkdir(parents=True)
        if receipt.is_file():shutil.copyfile(receipt,history/receipt.name)
        if log.is_file():shutil.copyfile(log,history/log.name)
    snapshot=q.BUILD/'source-snapshots'/(source_hash+'.lean');snapshot.parent.mkdir(exist_ok=True)
    if snapshot.exists():assert q.sha(snapshot)==source_hash
    else:shutil.copyfile(source,snapshot)
    started=time.time();record={'module':module,'source':str(source),'source_sha256':source_hash,
      'compiler_sha256':q.COMPILER,'command':command,'gate_sha256':gate_hash,
      'imports_sha256':before,'started_unix':started,'source_snapshot':str(snapshot),
      'driver_sha256':q.sha(__file__),
      'acceptance':'compiler diagnostic only; fresh owned-root and mathematical acceptance still required'}
    q.write(q.BUILD/'active.json',{**record,'status':'running'})
    with log.open('w') as stream:
        code=subprocess.run(command,cwd=q.REPO,env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
    stable=before==inventory() and source_hash==q.sha(source) and gate_hash==q.sha(gate)
    record.update(exit_code=code,inputs_stable=stable,status='passed' if code==0 and stable else 'failed',
      elapsed_seconds=time.time()-started,log_sha256=q.sha(log),
      outputs_sha256={str(p):q.sha(p) for p in stem.parent.glob(stem.name+'.*') if p.is_file()})
    q.write(receipt,record);q.write(q.BUILD/'active.json',record)
    print(json.dumps({k:record[k] for k in ['module','status','exit_code','inputs_stable','elapsed_seconds']}),flush=True)
    if log.stat().st_size:print(log.read_text(),flush=True)
    return 0 if record['status']=='passed' else 1

if __name__=='__main__':raise SystemExit(main())
