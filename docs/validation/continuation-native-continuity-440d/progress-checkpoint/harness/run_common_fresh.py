#!/usr/bin/env python3
"""Run unchanged repository planner and fresh-root gate, with scoped provenance."""
import argparse,fcntl,gc,hashlib,json,os,pathlib,shutil,subprocess,sys,time
import qualify as q

def git_tree(commit,paths):
    raw=subprocess.check_output(['git','ls-tree','-r','-z',commit,'--',*paths],cwd=q.REPO)
    result={}
    for item in raw.split(b'\0'):
        if not item:continue
        header,path=item.split(b'\t',1);mode,kind,blob=header.split()
        if kind==b'blob':result[path.decode()]={'git_blob':blob.decode(),'mode':mode.decode()}
    return result

def git_blob(path):
    data=pathlib.Path(path).read_bytes()
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def source_union(g,owned,validation_commit,primary_checkpoint,contribution):
    configuration=['lean-toolchain','lakefile.toml','lake-manifest.json','tools/lean/ci.py','tools/lean/lean_gate.py',str(contribution.relative_to(q.REPO))]
    expected=git_tree(validation_commit,['JainFirst',*configuration])
    primary=git_tree(primary_checkpoint,[m.replace('.','/')+'.lean' for m in owned])
    verified={}
    for m in g:
        if not m.startswith('JainFirst.'):continue
        rel=m.replace('.','/')+'.lean';actual=git_blob(q.source(m))
        assert actual==expected[rel]['git_blob'],('validation source differs',m,actual,expected[rel])
        if m in owned:assert actual==primary[rel]['git_blob'],('primary checkpoint source differs',m)
        verified[m]={'git_blob':actual,'source_sha256':q.sha(q.source(m)),
                     'source_path':str(q.source(m)),'owned':m in owned}
    for f in configuration:
        assert git_blob(q.REPO/f)==expected[f]['git_blob'],('validation configuration differs',f)
    return {'validation_commit':validation_commit,
      'validation_tree':subprocess.check_output(['git','rev-parse',validation_commit+'^{tree}'],cwd=q.REPO,text=True).strip(),
      'primary_published_checkpoint':primary_checkpoint,
      'actual_local_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=q.REPO,text=True).strip(),
      'mode':'current primary checkout sources plus exact pinned predecessor source overlay',
      'verified_project_module_count':len(verified),'verified_owned_module_count':len(owned),
      'modules':verified,'configuration_git_blobs':{f:expected[f]['git_blob'] for f in configuration},
      'all_sources_match_validation_tree':True}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--contribution',required=True,type=pathlib.Path)
    ap.add_argument('--validation-commit',required=True)
    ap.add_argument('--primary-checkpoint',required=True)
    ap.add_argument('--memory-mib',type=int,default=3000);args=ap.parse_args()
    gate_state=pathlib.Path('/workspace/library-files/jain-440d-gate')
    gate_state.mkdir(parents=True,exist_ok=True)
    with (q.BUILD/'common-gate.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        spec=json.loads(args.contribution.read_bytes());owned=set(spec['roots']+spec['audits'])
        g,missing=q.graph(list(owned));assert not missing,missing
        union_before=source_union(g,owned,args.validation_commit,args.primary_checkpoint,args.contribution)
        source_before={m:q.sha(q.source(m)) for m in g}
        config_before={f:q.sha(q.REPO/f) for f in ['lean-toolchain','lakefile.toml','lake-manifest.json']}
        assert q.sha(q.RUNTIME/'bin/lean')==q.COMPILER
        # A regular executable copy of the unchanged common worker gate avoids
        # modifying tracked executable bits or any producer file.
        gate=q.BUILD/'lean_gate.py';original=q.REPO/'tools/lean/lean_gate.py'
        if gate.exists():assert q.sha(gate)==q.sha(original)
        else:shutil.copyfile(original,gate);gate.chmod(0o755)
        linked=q.REPO/'.lake/build/lib/lean';linked.parent.mkdir(parents=True,exist_ok=True)
        if linked.exists() or linked.is_symlink():assert linked.resolve()==q.NS.resolve()
        else:linked.symlink_to(q.NS,target_is_directory=True)
        ci=q.REPO/'tools/lean/ci.py'
        env=dict(os.environ)
        env.update(PATH=str(q.RUNTIME/'bin')+os.pathsep+env.get('PATH',''),
          LEAN_PATH=str(q.NS),
          LEAN_SRC_PATH=os.pathsep.join([str(q.REPO),str(q.UPSTREAM),*[str(q.PACKAGES/p) for p in q.PREFIX.values()],str(q.RUNTIME/'src/lean')]),
          LEAN=str(gate),JAIN_REAL_LEAN=str(q.RUNTIME/'bin/lean'),
          JAIN_LEAN_SLOTS='/home/agent/jain-shared-lean-slots',JAIN_LEAN_JOBS='1',
          JAIN_LEAN_MEMORY_MIB=str(args.memory_mib))
        run=gate_state/'runs'/str(time.time_ns());run.mkdir(parents=True)
        # The unchanged common gate hardlinks borrowed files on this device and
        # copies only cross-device files. Check its exact inherited file scope.
        copy_bytes=0;copy_files=0;hardlink_files=0
        stems=[pathlib.Path(*m.split('.')) for m in owned]
        for src in [*(q.NS/'JainFirst').rglob('*'),*q.NS.glob('JainFirst.*')]:
            if not src.is_file():continue
            rel=src.relative_to(q.NS)
            if any(rel.parent==s.parent and rel.name.startswith(s.name+'.') for s in stems):continue
            if src.resolve().stat().st_dev!=run.stat().st_dev:
                copy_bytes+=src.stat().st_size;copy_files+=1
            else:hardlink_files+=1
        free_bytes=shutil.disk_usage(run).free
        storage={'cross_device_copy_bytes':copy_bytes,'cross_device_copy_files':copy_files,
          'same_device_hardlink_files':hardlink_files,'free_bytes_before':free_bytes,
          'reserved_owned_output_bytes':32*1024*1024}
        assert copy_bytes+storage['reserved_owned_output_bytes']<free_bytes,storage
        base=[sys.executable,str(ci),'--repo',str(q.REPO),'--state',str(gate_state)]
        plan=[*base,'plan','--contribution',str(args.contribution),'--output',str(run/'plan.json')]
        with (run/'plan-driver.log').open('w') as stream:
            subprocess.run(plan,cwd=q.REPO,env=env,stdout=stream,stderr=subprocess.STDOUT,check=True)
        value=json.loads((run/'plan.json').read_bytes());assert set(value['roots'])==owned
        command=[*base,'_strict','--plan',str(run/'plan.json'),'--run',str(run),'--memory-mib',str(args.memory_mib)]
        before={'ci_sha256':q.sha(ci),'gate_sha256':q.sha(gate),
          'driver_sha256':q.sha(__file__),'qualification_script_sha256':q.sha(q.__file__),
          'import_parser_sha256':q.sha(pathlib.Path(q.imports.__code__.co_filename))}
        record={'acceptance':'compiler evidence only; exhaustive audit and original-contract review still required',
          'command':command,'planner_command':plan,'source_sha256_before':source_before,
          'configuration_sha256_before':config_before,'compiler_sha256':q.COMPILER,
          'harness_sha256_before':before,'plan_sha256':q.sha(run/'plan.json'),
          'contribution_sha256':q.sha(args.contribution),'started_unix':time.time(),
          'source_union':union_before,'storage_preflight':storage}
        q.write(run/'invocation.json',record)
        q.write(q.BUILD/'common-gate-active.json',{'status':'running','run':str(run),'roots':sorted(owned)})
        # Keep metadata memory small while the admitted Lean worker elaborates.
        q.HASHES.clear();gc.collect()
        with (run/'driver.log').open('w') as stream:
            code=subprocess.run(command,cwd=q.REPO,env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
        after={'ci_sha256':q.sha(ci),'gate_sha256':q.sha(gate),
          'driver_sha256':q.sha(__file__),'qualification_script_sha256':q.sha(q.__file__),
          'import_parser_sha256':q.sha(pathlib.Path(q.imports.__code__.co_filename))}
        source_after={m:q.sha(q.source(m)) for m in source_before}
        config_after={f:q.sha(q.REPO/f) for f in config_before}
        union_after=source_union(g,owned,args.validation_commit,args.primary_checkpoint,args.contribution)
        stable=source_before==source_after and config_before==config_after and before==after and q.sha(q.RUNTIME/'bin/lean')==q.COMPILER
        stable=stable and union_before==union_after
        record.update(exit_code=code,inputs_stable=stable,source_sha256_after=source_after,
          configuration_sha256_after=config_after,harness_sha256_after=after,
          source_union_after=union_after,finished_unix=time.time())
        q.write(run/'invocation.json',record)
        q.write(q.BUILD/'common-gate-active.json',{'status':'finished','run':str(run),'exit_code':code,'inputs_stable':stable})
        print(json.dumps({'run':str(run),'exit_code':code,'inputs_stable':stable}),flush=True)
        return code if stable else 1

if __name__=='__main__':raise SystemExit(main())
