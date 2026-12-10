#!/usr/bin/env python3
"""New post-restart diagnostic. Dependency progress only, never acceptance.

Current-source closure and historical project output hashes are checked before
Lean. Final runtime/external six-facet checks and unchanged common fresh gates
are intentionally separate; this record cannot replace those gates.
"""
import fcntl, hashlib, json, os, re, subprocess, sys, time
from pathlib import Path

BASE = Path('/home/agent/jain-268b/build-restart')
REPO = Path('/home/agent/jain-268b/repo')
PACKAGES = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
RUNTIME = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain')
PRODUCER = Path('/workspace/library-files/jain-39a2-intermediate-cache/hosted-packets/hosted-0ac9/evidence')
BODIES = Path('/workspace/library-files/jain-39a2-intermediate-cache/recovery/bodies/.lake/build/lib/lean')
EXTERNAL = Path('/workspace/scratch/c70ead4e90cf/lean-build/area-certificate-metadata/provenance/external-artifacts.json')
PARTS = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
PREFIX = 'JainFirst.Unconditional.ContinuationLimitUniqueness.'
PKGS = dict(Mathlib='mathlib', TauCeti='TauCeti', Aesop='aesop', Batteries='batteries', Qq='Qq', Plausible='plausible', LeanSearchClient='LeanSearchClient', ProofWidgets='proofwidgets', ImportGraph='importGraph', Cli='Cli')
PINNED = {
 'control/provenance.json':'f97b52c6a7ea0f3e338ca05a16d174fb8e4b0262c7ccc9c01c6cb4c708fa7d4a',
 'control/source-graph.json':'a9c43416fa036ba8f5d2f8f51ddeeb7f100375cada3c2f74f860aebd8eca1b86',
 'run/strict-inherited.json':'2be7bdf6f1bcdc70d51e4115d10b208e06a82afc8b8d07a717f4c929761d0f13'}

def sha(p):
    with Path(p).open('rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()

def write(p, data):
    Path(p).parent.mkdir(parents=True, exist_ok=True)
    Path(p).write_text(json.dumps(data, indent=2, sort_keys=True)+'\n')

def source(module):
    relative = Path(module.replace('.', '/')+'.lean')
    top = module.split('.')[0]
    if top == 'JainFirst': return REPO/relative
    if top in ('Init','Lean','Std','Lake'): return RUNTIME/'src/lean'/relative
    return PACKAGES/PKGS[top]/relative

def imports(path):
    result=[]; depth=0
    with path.open() as stream:
        for raw in stream:
            clean=[]; i=0
            while i<len(raw):
                if raw.startswith('/-',i): depth+=1; i+=2
                elif depth and raw.startswith('-/',i): depth-=1; i+=2
                elif depth: i+=1
                elif raw.startswith('--',i): break
                else: clean.append(raw[i]); i+=1
            line=''.join(clean).strip()
            if not line or line in ('module','prelude'): continue
            m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(.+)',line)
            if not m: break
            result.extend(x for x in m.group(1).split() if x!='all')
    return list(dict.fromkeys(result))

def remap(p):
    if '/.lake/packages/' in p: return PACKAGES/p.split('/.lake/packages/',1)[1]
    if '/src/lean/' in p: return RUNTIME/'src/lean'/p.split('/src/lean/',1)[1]
    if '/JainFirst/' in p: return REPO/'JainFirst'/p.split('/JainFirst/',1)[1]
    raise ValueError('Unmapped historical source: '+p)

def main():
    root = sys.argv[1] if len(sys.argv)>1 else PREFIX+'EndComparison'
    stamp = str(time.time_ns()); run=BASE/('diagnostic-'+stamp); run.mkdir()
    ns=Path(sys.argv[2]) if len(sys.argv)>2 else run/'namespace'; ns.mkdir(exist_ok=True)
    (run/'driver.py').write_bytes(Path(__file__).read_bytes())
    record={'kind':'new-post-restart-provisional-strict-diagnostic', 'acceptance':'none',
        'remaining_gates':['full runtime authentication','external six-facet authentication','unchanged common fresh owned-root checks','exhaustive audit and independent review'],
        'module':root,'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=REPO,text=True).strip(),
        'driver_sha256':sha(__file__),'run':str(run)}
    write(run/'progress.json',record)
    for p,h in PINNED.items(): assert sha(PRODUCER/p)==h,p
    assert sha(EXTERNAL)=='de2a5497c5225def49e8577e556c801da2a416b132b1e8dca693bcd79e145f3a'
    compiler=RUNTIME/'bin/lean'; compiler_hash=sha(compiler)
    assert compiler_hash=='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
    producer=json.loads((PRODUCER/'control/provenance.json').read_text())
    for p,h in producer['identity']['configuration'].items(): assert sha(REPO/p)==h,p
    manifest=json.loads((REPO/'lake-manifest.json').read_text())
    for p in manifest['packages']:
        head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=PACKAGES/p['name'],text=True).strip()
        assert head==p['rev'],(p['name'],head,p['rev'])
    graph=json.loads((PRODUCER/'control/source-graph.json').read_text())['modules']
    old=json.loads((PRODUCER/'run/strict-inherited.json').read_text())
    assert old['inputs_stable'] is True
    facets={p.split('/strict/',1)[1]:v['sha256'] for p,v in old['borrowed'].items()}
    ext=json.loads(EXTERNAL.read_text())
    closure={}; ordered=[]
    def visit(m):
        if m in closure or m.split('.')[0] in ('Init','Lean','Std','Lake'): return
        p=source(m); deps=imports(p); closure[m]={'source':str(p),'source_sha256':sha(p),'imports':deps}
        for d in deps: visit(d)
        ordered.append(m)
    visit(root)
    missing=[]; outputs={}; inputs={}
    for m in ordered:
        row=closure[m]; p=Path(row['source']); inputs[str(p)]=row['source_sha256']
        if m==root: continue
        prefix=m.replace('.','/')
        if m.startswith('JainFirst.'):
            g=graph.get(m)
            okay=g is not None and g['source_sha256']==row['source_sha256'] and set(g['project_imports'])=={d for d in row['imports'] if d.startswith('JainFirst.')}
            if okay:
                for q,h in g['source_inputs'].items():
                    current=remap(q); actual=sha(current); inputs[str(current)]=actual
                    if actual!=h: okay=False
            files={s:(BODIES/(prefix+s),facets.get(prefix+s)) for s in PARTS}
            if not okay or any(not p.is_file() or h is None for p,h in files.values()): missing.append(m); continue
            for p,h in files.values(): assert sha(p)==h,str(p)
        else:
            e=ext[m]; assert e['source_sha256']==row['source_sha256'],m
            files={s:(remap(e['artifacts'][s]['path']),e['artifacts'][s]['sha256']) for s in PARTS}
            assert all(p.is_file() for p,h in files.values()),m
        outputs[m]={s:{'path':str(p),'sha256':h} for s,(p,h) in files.items()}
        for s,(p,h) in files.items():
            target=ns/(prefix+s); target.parent.mkdir(parents=True,exist_ok=True)
            if target.is_symlink(): assert target.resolve()==p.resolve(),str(target)
            else: target.symlink_to(p)
    write(run/'source-closure.json',closure)
    write(run/'inherited.json',{'modules':outputs,'missing':missing,'input_hashes':inputs,'acceptance':'provisional-no-credit'})
    assert not missing,missing
    destination=ns/root.replace('.','/'); destination.parent.mkdir(parents=True,exist_ok=True)
    assert not list(destination.parent.glob(destination.name+'.*'))
    env=os.environ.copy(); env['LEAN_PATH']=str(ns); env['PATH']=str(RUNTIME/'bin')+os.pathsep+env['PATH']
    command=[str(compiler),'-DwarningAsError=true','-j1','-M6000','-o',str(destination)+'.olean','-i',str(destination)+'.ilean',str(source(root))]
    record.update(command=command,compiler_sha256=compiler_hash,source_sha256=closure[root]['source_sha256'],closure_modules=len(closure),inherited_modules=len(outputs),started_unix=time.time())
    write(run/'progress.json',record); print('START '+str(run)+' '+str(len(closure))+' modules',flush=True)
    lock=Path('/home/agent/jain-shared-lean-slots/0'); lock.parent.mkdir(parents=True,exist_ok=True)
    with lock.open('a') as slot, (run/'lean.log').open('w') as log:
        fcntl.flock(slot,fcntl.LOCK_EX)
        proc=subprocess.run(command,cwd=REPO,env=env,stdout=log,stderr=subprocess.STDOUT)
    record.update(exit_code=proc.returncode,elapsed_seconds=time.time()-record['started_unix'],log_sha256=sha(run/'lean.log'),inputs_stable=all(sha(p)==h for p,h in inputs.items()),outputs_sha256={str(p):sha(p) for p in destination.parent.glob(destination.name+'.*') if p.is_file()})
    write(run/'result.json',record); print(json.dumps(record),flush=True); print((run/'lean.log').read_text(),flush=True)
    return proc.returncode

if __name__=='__main__': sys.exit(main())
