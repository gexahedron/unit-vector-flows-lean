#!/usr/bin/env python3
"""Private-output Lean closure builder; never mutates shared source roots."""
import argparse, concurrent.futures, errno, hashlib, json, os, pathlib, re, subprocess, sys, time, shutil

BASE = pathlib.Path(os.environ.get('ORDINARY_CI_BASE', '/workspace/scratch/cbf0fcea624f'))
REPO = BASE / 'unit-vector-flows-lean'
SHARED = pathlib.Path(os.environ.get('ORDINARY_CI_SHARED_REPO', '/workspace/scratch/5fb2342231f8/unit-vector-flows-lean'))
TOOLCHAIN = pathlib.Path(os.environ.get('ORDINARY_CI_TOOLCHAIN', '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux'))
LEAN = TOOLCHAIN / 'bin/lean'
PACKAGES = [p['name'] for p in json.loads((REPO/'lake-manifest.json').read_text())['packages']]
ROOTS = [REPO] + [SHARED/'.lake/packages'/p for p in PACKAGES]
BUILDROOTS = [BASE/'build/lib/lean'] + [BASE/'build/packages'/p/'lib/lean' for p in PACKAGES]
CACHEROOTS = [BASE/'build/tauceti-cache/.lake/build/lib/lean'] + [SHARED/'.lake/packages'/p/'.lake/build/lib/lean' for p in PACKAGES]
SHARED_BUILDS = [SHARED/'.lake/packages'/p/'.lake/build/lib/lean' for p in PACKAGES]
BUILTIN = TOOLCHAIN/'lib/lean'
LOGS = BASE/'build/logs'
RECEIPTS = BASE/'build/receipts'
for p in BUILDROOTS + [LOGS, RECEIPTS]: p.mkdir(parents=True, exist_ok=True)
ENV = os.environ.copy()
ENV['PATH'] = str(TOOLCHAIN/'bin') + os.pathsep + ENV['PATH']
ENV['LEAN_PATH'] = os.pathsep.join(str(p) for p in BUILDROOTS)
ENV['LEAN_SRC_PATH'] = os.pathsep.join(str(p) for p in ROOTS)
ENV['MATHLIB_CACHE_DIR'] = str(BASE/'build/mathlib-cache')
CONFIGS = [REPO/p for p in ['lean-toolchain','lake-manifest.json','lakefile.toml']]

# CI1 exhausted the normal kernel memory limit in this inherited module.
# Its larger allowance is exclusive: all other compiler children must finish
# before it starts, and no other compiler is admitted until it has finished.
EXCLUSIVE_COMPILER_MEMORY_MIB = {
    'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision': 10000,
}
EXCLUSIVE_COMPILER_RESERVE_MIB = 2048

def compiler_memory_mib(module):
    return EXCLUSIVE_COMPILER_MEMORY_MIB.get(module, 5000)

def compiler_admission(ready, active, capacity, available_mib):
    """Pure admission policy; return selected modules and any resource blocker."""
    active = tuple(active)
    if any(module in EXCLUSIVE_COMPILER_MEMORY_MIB for module in active):
        return [], None
    exclusive = next((module for module in ready
                      if module in EXCLUSIVE_COMPILER_MEMORY_MIB), None)
    if exclusive is not None:
        if active or capacity < 1:
            return [], None
        required = compiler_memory_mib(exclusive) + EXCLUSIVE_COMPILER_RESERVE_MIB
        if available_mib is None or available_mib < required:
            return [], (f'{exclusive} requires {required} MiB available before its '
                        f'exclusive compile; observed {available_mib} MiB')
        return [exclusive], None
    return ready[:max(0, capacity - len(active))], None

_HASH_CACHE = {}
def sha(path):
    stat = path.stat()
    key = (str(path), stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
    if key not in _HASH_CACHE:
        value = hashlib.sha256(path.read_bytes()).hexdigest()
        after = path.stat()
        if (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns) != (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns):
            return sha(path)
        _HASH_CACHE[key] = value
    return _HASH_CACHE[key]

def strip_comments(s):
    out=[]; i=0; nesting=0
    while i<len(s):
        if s[i:i+2]=='/-':nesting+=1;i+=2
        elif nesting and s[i:i+2]=='-/':nesting-=1;i+=2
        elif nesting:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif s[i:i+2]=='--':
            j=s.find('\n',i);i=len(s) if j<0 else j
        else:out.append(s[i]);i+=1
    return ''.join(out)

def imports(source):
    # Imports occur only in the header; a very large body need not be scanned.
    body=source.read_text()
    cut=re.search(r'(?m)^\s*(?:public section|namespace |open |noncomputable |section |variable |def |theorem |abbrev |instance |structure |class |set_option )',body)
    text=strip_comments(body[:cut.start()] if cut else body)
    result=[]
    for line in text.splitlines():
        if not line.strip() or line.strip() in {'module','prelude'}:continue
        m=re.match(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$',line)
        if m:
            for name in m.group(1).split():
                if re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*',name):result.append(name)
        else:break
    return result

def locate(module):
    rel=pathlib.Path(*module.split('.'))
    for root,out in zip(ROOTS,BUILDROOTS):
        src=(root/rel).with_suffix('.lean')
        if src.exists():
            dest=(out/rel).with_suffix('.olean')
            if root != REPO and not all(p.is_file() for p in outputs(dest)):
                for cache in CACHEROOTS:
                    cached=(cache/rel).with_suffix('.olean')
                    if all(p.is_file() for p in outputs(cached)):
                        for old,new in zip(outputs(cached),outputs(dest)):
                            if new.is_file():continue
                            new.parent.mkdir(parents=True,exist_ok=True)
                            if new.is_symlink():new.unlink()
                            new.symlink_to(old)
                        return src,dest,root
            return src,dest,root
    if (BUILTIN/rel).with_suffix('.olean').exists():return None,None,None
    raise FileNotFoundError('Cannot resolve '+module)

def closure(targets):
    nodes={}
    def visit(m):
        if m in nodes:return
        src,out,root=locate(m)
        if src is None:return
        nodes[m]={'source':src,'output':out,'root':root,'imports':imports(src)}
        for d in nodes[m]['imports']:visit(d)
    for m in targets:visit(m)
    return nodes

def outputs(out):
    return [out, pathlib.Path(str(out)+'.private'),pathlib.Path(str(out)+'.server'),out.with_suffix('.ir'),out.with_suffix('.ilean'),pathlib.Path(str(out.with_suffix('.ir'))+'.sig')]

def effective_output(module,out):
    if out.exists():return out
    if module.startswith(('JainFirst','TauCeti')):return out
    rel=pathlib.Path(*module.split('.')).with_suffix('.olean')
    for shared in SHARED_BUILDS:
        candidate=shared/rel
        if all(p.exists() for p in outputs(candidate)):return candidate
    return out

def link_shared_external():
    # Read pinned external cache directories directly. Partial namespace copies
    # can omit IR signatures required by Lean 4.36 module imports.
    return 0

def snapshot(node):
    paths=[node['source']]+CONFIGS
    for m in node['imports']:
        src,out,_=locate(m)
        if src is not None:
            out=effective_output(m,out)
            paths += [src] + [p for p in outputs(out) if p.exists()]
    return {str(p):sha(p) for p in paths}

def adopt(module,node):
    """Reuse a sibling result only when exact source, configuration, imports and
    all six emitted artifacts agree with its successful stable receipt."""
    if os.environ.get('ORDINARY_CI_DISABLE_PEER_REUSE') == '1':return False
    if node['root'] != REPO:return False
    for sibling in [pathlib.Path('/workspace/scratch/5fb2342231f8'),pathlib.Path('/workspace/scratch/33b22a72589c')]:
        sr=sibling/'unit-vector-flows-lean'
        for folder in ['strict','inherited','receipts']:
            rp=sibling/'build'/folder/(module+'.json')
            if not rp.exists():continue
            try:
                r=json.loads(rp.read_text())
                if r.get('exit_code')!=0 or not r.get('stable') or not (r.get('all_six_artifacts') or r.get('all_five_artifacts')):continue
                expected={str((sr/k).resolve()) if not pathlib.Path(k).is_absolute() else str(pathlib.Path(k).resolve()):v for k,v in r['source_and_imports_after'].items()}
                sp=sr/node['source'].relative_to(REPO)
                if expected.get(str(sp.resolve()))!=sha(node['source']):continue
                if any(expected.get(str((sr/p.name).resolve()))!=sha(p) for p in CONFIGS):continue
                valid=True
                for m in node['imports']:
                    ds,do,dr=locate(m)
                    if ds is None:continue
                    fs=sr/ds.relative_to(REPO) if dr==REPO else sr/'.lake/packages'/dr.name/ds.relative_to(dr)
                    if expected.get(str(fs.resolve()))!=sha(ds):valid=False;break
                    for op in outputs(do):
                        if not op.is_file():valid=False;break
                        suffix=str(op).split(m.replace('.','/'))[-1]
                        matches=[v for k,v in expected.items() if k.endswith('/'+m.replace('.','/')+suffix)]
                        if sha(op) not in matches:valid=False;break
                    if not valid:break
                if not valid:continue
                foreign={str((sr/k).resolve()) if not pathlib.Path(k).is_absolute() else str(pathlib.Path(k).resolve()):v for k,v in r['artifacts'].items()}
                items=[]
                for dest in outputs(node['output']):
                    suffix=str(dest).split(module.replace('.','/'))[-1]
                    sources=[pathlib.Path(k) for k,v in foreign.items() if k.endswith('/'+module.replace('.','/')+suffix) and pathlib.Path(k).is_file() and sha(pathlib.Path(k))==v]
                    if len(sources)!=1:valid=False;break
                    items.append((sources[0],dest,foreign[str(sources[0])]))
                if not valid:continue
                before=snapshot(node)
                for src,dest,expected_hash in items:
                    dest.parent.mkdir(parents=True,exist_ok=True)
                    dest.unlink(missing_ok=True)
                    try:
                        os.link(src,dest)
                    except OSError as error:
                        if error.errno != errno.EXDEV:raise
                        dest.symlink_to(src)
                after=snapshot(node)
                if before!=after or any(sha(dest)!=expected_hash for _,dest,expected_hash in items):continue
                rec={'module':module,'verificationKind':'exact-input-sibling-reuse','source_receipt':str(rp),'source_receipt_sha256':sha(rp),'exit_code':0,'stable':True,'all_six_artifacts':True,'source_and_imports_before':before,'source_and_imports_after':after,'artifacts':{str(p):sha(p) for p in outputs(node['output'])},'warningAsError':False}
                (RECEIPTS/(module+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
                return True
            except (OSError,ValueError,KeyError):continue
    return False

def build_one(module,node,strict):
    if not strict and adopt(module,node):return True,'adopted exact-input sibling result'
    src,out,root=node['source'],node['output'],node['root']
    assert out.is_relative_to(BASE), ('refuse shared-output mutation', str(out))
    out.parent.mkdir(parents=True,exist_ok=True)
    # Replayed project artifacts may have been hardlinked from another lane.
    # Always replace our own directory entries before a fresh compiler writes.
    for part in outputs(out):
        part.unlink(missing_ok=True)
    before=snapshot(node)
    command=[str(LEAN),'-j1',f'-M{compiler_memory_mib(module)}']
    if strict:command+=['-DwarningAsError=true']
    command += ['-o',str(out),'-i',str(out.with_suffix('.ilean')),str(src)]
    start=time.monotonic()
    actualroot=src.resolve()
    for _ in module.split('.'): actualroot=actualroot.parent
    result=subprocess.run(command,cwd=actualroot,env=ENV,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (LOGS/(module+'.log')).write_bytes(result.stdout)
    after=snapshot(node)
    receipt={'module':module,'command':command,'cwd':str(root),'source_and_imports_before':before,'source_and_imports_after':after,'stable':before==after,'exit_code':result.returncode,'seconds':round(time.monotonic()-start,3),'warningAsError':strict,'artifacts':{str(p):sha(p) for p in outputs(out) if p.exists()},'all_six_artifacts':all(p.exists() for p in outputs(out)),'log_sha256':hashlib.sha256(result.stdout).hexdigest(),'compilerDistribution':{'release':'v4.36.0','lean_binary_sha256':sha(LEAN)}}
    (RECEIPTS/(module+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    if result.returncode or before!=after:
        return False,result.stdout.decode(errors='replace')[-16000:]
    return True,''

def run(targets,jobs,strict_roots,plan=False,wait_external=False):
    nodes=closure(targets)
    if plan:
        data={m:{k:str(v) if isinstance(v,pathlib.Path) else v for k,v in n.items()} for m,n in nodes.items()}
        (BASE/'build/closure.json').write_text(json.dumps(data,indent=2)+'\n')
        cache=[m for m,n in nodes.items() if not (m.startswith('JainFirst.') or m=='JainFirst' or m.startswith('TauCeti.'))]
        (BASE/'build/mathlib-cache-targets.txt').write_text('\n'.join(cache)+'\n')
        print(f'{len(nodes)} closure modules, {len(cache)} cache targets',flush=True)
        return 0
    linked=link_shared_external()
    print(f'Linked {linked} immutable pinned external cache artifacts',flush=True)
    done=set(); pending=set(nodes); running={}; failed=False
    # Failed reuse checks are retried periodically: sibling receipts can arrive
    # while our one permitted compiler is busy, but unchanged failures should
    # not rescan and hash the same inputs on every scheduler iteration.
    adoption_retry_after={}
    for m,n in nodes.items():
        if all(p.is_file() for p in outputs(effective_output(m,n['output']))) and m not in strict_roots:
            receipt=RECEIPTS/(m+'.json')
            if not m.startswith('JainFirst'):
                done.add(m)
            elif receipt.exists():
                r=json.loads(receipt.read_text())
                if r['exit_code']==0 and r['stable'] and r['source_and_imports_after']==snapshot(n) and all(sha(pathlib.Path(p))==h for p,h in r['artifacts'].items()):done.add(m)
    # A cached import is usable only if its own full source closure is usable.
    # In particular, a changed ancestor must invalidate cached descendants even
    # before the ancestor's new artifacts have been emitted.
    changed=True
    while changed:
        invalid={m for m in done if any(d in nodes and d not in done for d in nodes[m]['imports'])}
        changed=bool(invalid)
        done-=invalid
    pending-=done
    print(f'Build {len(pending)} modules; reuse {len(done)} cached modules; jobs {jobs}',flush=True)
    def foreign_running():
        if os.environ.get('ORDINARY_CI_DISABLE_PEER_REUSE') == '1':return []
        result=[]
        for path in [pathlib.Path('/workspace/scratch/33b22a72589c/build/replay-status.json'), pathlib.Path('/workspace/scratch/5fb2342231f8/build/replay-summary.json')]:
            try:
                if time.time()-path.stat().st_mtime<180:
                    result.extend(json.loads(path.read_text()).get('running',[]))
            except (OSError,ValueError):pass
        return result
    def record_status():
        status={'total':len(nodes),'done':len(done),'pending':len(pending),'running':sorted(running.values()),'failed':failed,'jobs':jobs,'unix_time':time.time(),'strict_roots_done':sorted(done&set(strict_roots))}
        (BASE/'build/replay-status.json').write_text(json.dumps(status,indent=2)+'\n')
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            for m in list(pending):
                if nodes[m]['root'] != REPO:
                    ds,do,dr=locate(m)
                    if all(p.is_file() for p in outputs(do)):
                        nodes[m]['output']=do
                        done.add(m);pending.remove(m)
            if not failed:
                priorities=set((BASE/'build/priority-modules.txt').read_text().split()) if (BASE/'build/priority-modules.txt').exists() else set()
                elsewhere=foreign_running()
                # Reuse does not consume a compiler slot.  Walk ready cached
                # modules to a fixed point before submitting fresh compilers;
                # each adopted ancestor may unlock another exact-input receipt.
                # Only actual completed imports count, never merely old files.
                while True:
                    active=set(running.values())
                    now=time.monotonic()
                    reusable=sorted((m for m in pending
                        if m not in strict_roots and m not in active and m not in elsewhere
                        and nodes[m]['root']==REPO
                        and adoption_retry_after.get(m,0)<=now
                        and all(d not in nodes or d in done for d in nodes[m]['imports'])),
                        key=lambda m:(m not in priorities,m))
                    adopted=False
                    for m in reusable:
                        if adopt(m,nodes[m]):
                            pending.remove(m);done.add(m)
                            adoption_retry_after.pop(m,None)
                            adopted=True
                            print(f'[{len(done)}/{len(nodes)}] {m} adopted exact-input sibling result',flush=True)
                        else:
                            adoption_retry_after[m]=time.monotonic()+10
                    if not adopted:break
                    record_status()
                    elsewhere=foreign_running()
                elsewhere=foreign_running()
                available_jobs=min(jobs,max(2,8-len(elsewhere)))
                available_mib=None
                for line in pathlib.Path('/proc/meminfo').read_text().splitlines():
                    if line.startswith('MemAvailable:'):
                        available_mib=int(line.split()[1])//1024
                        available_jobs=min(available_jobs,1 if available_mib<2048 else 2 if available_mib<3072 else jobs)
                        break
                ready=sorted((m for m in pending if m not in elsewhere and (not wait_external or nodes[m]['root']==REPO) and all(d not in nodes or d in done for d in nodes[m]['imports'])),key=lambda m:(m not in priorities,m))
                admitted,blocked=compiler_admission(ready,running.values(),available_jobs,available_mib)
                if blocked:
                    failed=True
                    print('Blocked:',blocked,flush=True)
                    record_status()
                    return 1
                for m in admitted:
                    if m in EXCLUSIVE_COMPILER_MEMORY_MIB:
                        print(f'Exclusive compile {m}: -M{compiler_memory_mib(m)}; '
                              f'{available_mib} MiB available; '
                              f'{EXCLUSIVE_COMPILER_RESERVE_MIB} MiB reserved headroom',flush=True)
                    pending.remove(m)
                    running[pool.submit(build_one,m,nodes[m],m in strict_roots)]=m
            record_status()
            if not running:
                if pending and wait_external:
                    time.sleep(2);continue
                if pending:print('Blocked:',sorted(pending)[:10],flush=True);return 1
                break
            completed,_=concurrent.futures.wait(running,timeout=2,return_when=concurrent.futures.FIRST_COMPLETED)
            for future in completed:
                m=running.pop(future)
                try:ok,msg=future.result()
                except Exception as e:ok,msg=False,repr(e)
                if ok:
                    done.add(m)
                    print(f'[{len(done)}/{len(nodes)}] {m} {msg}',flush=True)
                else:
                    print(f'FAILED {m}\n{msg}',flush=True);failed=True
            record_status()
            if failed and not running:return 1
    return int(failed)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('targets',nargs='*');p.add_argument('--jobs',type=int,default=3);p.add_argument('--plan',action='store_true');p.add_argument('--strict',action='store_true');p.add_argument('--env',action='store_true');p.add_argument('--cache',action='store_true');p.add_argument('--wait-external',action='store_true');a=p.parse_args()
    if a.env:print(json.dumps({k:ENV[k] for k in ['PATH','LEAN_PATH','LEAN_SRC_PATH','MATHLIB_CACHE_DIR']},indent=2));sys.exit(0)
    if a.cache:
        cmd=[str(LEAN),'--run',str(ROOTS[PACKAGES.index('mathlib')+1]/'Cache/Main.lean'),'get']+a.targets
        sys.exit(subprocess.run(cmd,cwd=REPO,env=ENV).returncode)
    sys.exit(run(a.targets,a.jobs,set(a.targets) if a.strict else set(),a.plan,a.wait_external))
