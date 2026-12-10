#!/usr/bin/env python3
"""Private bounded-memory current-source diagnostic using unchanged strict compiler driver.

Reads only one prequalified JSON map entry at a time. Never modifies donor sources
or artifacts. Full artifact/source hashes are streamed to JSONL rather than copied
into large in-memory provenance maps. Compiler results are not action acceptance.
"""
from pathlib import Path
import argparse, fcntl, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time
BASE = Path('/home/agent/jain-5b52/build')
REPO = Path('/home/agent/jain-5b52/repo')
RUNTIME = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain')
PACKAGES = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
SURVEY = BASE/'survey-1796856666495354187/survey.json'
RUNTIME_META = Path('/home/agent/jain-1d3d/build/runtime-qualification.json')
PKGS = dict(Mathlib='mathlib',TauCeti='TauCeti',Aesop='aesop',Batteries='batteries',Qq='Qq',Plausible='plausible',LeanSearchClient='LeanSearchClient',ProofWidgets='proofwidgets',ImportGraph='importGraph',Cli='Cli')

def sha(path):
    with Path(path).open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()

def write(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('w') as f: json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

def stream_map(path,key):
    """Strictly parse our indent=2 JSON object's map, one member at a time."""
    found=False; block=[]
    with Path(path).open() as f:
        for line in f:
            if not found:
                if line.rstrip() == '  '+json.dumps(key)+': {': found=True
                continue
            if line.startswith('  }'):
                if block: raise ValueError('Unterminated map member in '+key)
                return
            if line.startswith('    "'):
                if block: raise ValueError('Overlapping map member in '+key)
                block=[line]
                if line.rstrip().endswith('{'): continue
            elif block: block.append(line)
            elif line.strip(): raise ValueError('Unexpected map formatting in '+key)
            if block and (line.startswith('    }') or not block[0].rstrip().endswith('{')):
                text=''.join(block).strip().rstrip(',')
                row=json.loads('{'+text+'}')
                if len(row)!=1: raise ValueError('Bad map member')
                yield next(iter(row.items()))
                block=[]
    if not found: raise ValueError('Missing map section '+key)
    raise ValueError('Unterminated map '+key)

def source(module):
    rel=Path(module.replace('.','/')+'.lean');top=module.split('.')[0]
    if top=='JainFirst':return REPO/rel
    if top in ('Init','Lean','Std','Lake'):return RUNTIME/'src/lean'/rel
    return PACKAGES/PKGS[top]/rel

def imports(path):
    result=[];depth=0
    for raw in Path(path).read_text().splitlines():
        clean=[];i=0
        while i<len(raw):
            if raw.startswith('/-',i):depth+=1;i+=2
            elif depth and raw.startswith('-/',i):depth-=1;i+=2
            elif depth:i+=1
            elif raw.startswith('--',i):break
            else:clean.append(raw[i]);i+=1
        line=''.join(clean).strip()
        if not line or line in ('module','prelude'):continue
        match=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(.+)',line)
        if not match:break
        result.extend(x for x in match.group(1).split() if x!='all')
    return list(dict.fromkeys(result))

def closure(roots):
    rows={};order=[];active=set()
    def visit(m):
        if m.split('.')[0] in ('Init','Lean','Std','Lake'):return
        if m in active:raise ValueError('Import cycle '+m)
        if m in rows:return
        active.add(m);p=source(m);ds=imports(p)
        rows[m]={'source':str(p),'source_sha256':sha(p),'imports':ds}
        for dep in ds:visit(dep)
        active.remove(m);order.append(m)
    for m in roots:visit(m)
    return rows,order

def prepare(roots,run):
    rows,order=closure(roots);owned=set(roots);missing=set(rows)-owned
    selected=run/'selected.jsonl'
    with selected.open('w') as out:
        for m,row in stream_map(SURVEY,'candidates'):
            if m not in missing:continue
            if row['source_sha256'] != rows[m]['source_sha256']:continue
            if row['imports'] != rows[m]['imports']:continue
            out.write(json.dumps({'module':m,**row},sort_keys=True)+'\n');missing.remove(m)
    if missing:
        write(run/'missing.json',{'modules':sorted(missing)})
        raise ValueError('Missing current qualified inputs: '+', '.join(sorted(missing)[:20]))
    print('Selected '+str(len(rows)-len(owned))+' dependencies; zero missing',flush=True)
    strict=run/'strict';strict.mkdir()
    checked=0
    with (run/'inputs.jsonl').open('w') as inventory, selected.open() as selected_in:
        for line in selected_in:
            row=json.loads(line);m=row['module'];p=source(m)
            if sha(p)!=row['source_sha256']:raise ValueError('Source changed '+m)
            inventory.write(json.dumps({'kind':'source','module':m,'path':str(p),'sha256':row['source_sha256']})+'\n')
            for suffix,item in row['outputs'].items():
                original=Path(item['path']);actual=sha(original)
                if actual!=item['sha256']:raise ValueError('Artifact changed '+str(original))
                target=strict/(m.replace('.','/')+suffix);target.parent.mkdir(parents=True,exist_ok=True)
                target.symlink_to(original.resolve())
                inventory.write(json.dumps({'kind':'output','module':m,'path':str(original),'sha256':actual,'view':str(target)})+'\n')
                checked+=1
            if checked%3000==0:print('Authenticated '+str(checked)+' facets',flush=True)
    for m in roots:
        stem=strict/m.replace('.','/')
        if list(stem.parent.glob(stem.name+'.*')):raise ValueError('Owned output leaked '+m)
    write(run/'dependency-qualification.json',{'status':'passed','candidate_survey':str(SURVEY),'candidate_survey_sha256':sha(SURVEY),'source_modules':len(rows),'authenticated_facets':checked,'inputs_jsonl_sha256':sha(run/'inputs.jsonl'),'acceptance':'dependency progress only'})
    print('Dependency authentication complete: '+str(checked),flush=True)

def runtime(run):
    expected='806fe8069de9a31775c9c8209c26441f0f4953ce0d89151efa15a41758c7bc2d'
    if sha(RUNTIME_META)!=expected:raise ValueError('Runtime metadata changed')
    checked=0
    with (run/'runtime-inputs.jsonl').open('w') as f:
        for relative,row in stream_map(RUNTIME_META,'verified'):
            p=RUNTIME/relative
            if not p.resolve().is_relative_to(RUNTIME.resolve()):raise ValueError('Runtime path escapes')
            if row['kind']=='symlink' and not p.is_symlink():raise ValueError('Runtime kind changed')
            actual=sha(p)
            if actual!=row['sha256']:raise ValueError('Runtime changed '+relative)
            f.write(json.dumps({'path':str(p),'sha256':actual,'kind':row['kind']})+'\n');checked+=1
    write(run/'runtime-qualification.json',{'status':'passed','verified':checked,'metadata_sha256':expected,'inventory_sha256':sha(run/'runtime-inputs.jsonl'),'acceptance':'compiler distribution identity only'})
    print('Runtime authenticated: '+str(checked),flush=True)

def compile_phase(roots,audits,run,memory):
    spec=importlib.util.spec_from_file_location('jain_5b52_ci',REPO/'tools/lean/ci.py');ci=importlib.util.module_from_spec(spec);spec.loader.exec_module(ci)
    plan=ci.plan(REPO,roots=roots);plan['audits']=audits;plan['action']='continuation-maps--breaking-energy-convergence'
    plan_path=run/'plan.json';write(plan_path,plan)
    gate=run/'lean-gate';shutil.copyfile(REPO/'tools/lean/lean_gate.py',gate);gate.chmod(0o755)
    env={'PATH':str(RUNTIME/'bin')+os.pathsep+os.environ['PATH'],'LEAN_PATH':str(run/'strict'),'LEAN_SRC_PATH':os.pathsep.join([str(REPO),*(str(p) for p in sorted(PACKAGES.iterdir()) if p.is_dir()),str(RUNTIME/'src/lean')]),'LEAN':str(gate),'LEAN_SYSROOT':str(RUNTIME),'JAIN_REAL_LEAN':str(RUNTIME/'bin/lean'),'JAIN_LEAN_SLOTS':'/home/agent/jain-shared-lean-slots','JAIN_LEAN_JOBS':'1','JAIN_LEAN_MEMORY_MIB':str(memory),'LEAN_NUM_THREADS':'1'}
    os.environ.update(env)
    write(run/'environment.json',env)
    write(run/'method.json',{'common_function':'_strict_check_seeded','common_driver_sha256':sha(REPO/'tools/lean/ci.py'),'wrapper_sha256':sha(__file__),'roots':roots,'audits':audits,'compiler_sha256':sha(RUNTIME/'bin/lean'),'acceptance':'diagnostic compiler checks only'})
    result=ci._strict_check_seeded(REPO,BASE,plan_path,run,memory)
    stable=True
    with (run/'inputs.jsonl').open() as f:
        for line in f:
            row=json.loads(line)
            if sha(row['path'])!=row['sha256']:stable=False;break
    write(run/'completion.json',{'exit_code':result,'import_sources_and_outputs_stable':stable,'acceptance':'compiler checks only; mathematical/evidence review remains'})
    print('COMPLETED '+str(run)+' exit='+str(result)+' stable='+str(stable),flush=True)
    return result if stable else 1

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--root',action='append',default=[]);ap.add_argument('--audit',action='append',default=[]);ap.add_argument('--memory-mib',type=int,default=2000);ap.add_argument('--phase',choices=['prepare','compile','all'],default='all');ap.add_argument('--run',type=Path);a=ap.parse_args()
    roots=a.root+a.audit;run=a.run or BASE/('stream-'+str(time.time_ns()));run.mkdir(parents=True,exist_ok=True)
    if a.phase in ['prepare','all']:
        with open('/home/agent/jain-shared-lean-slots/0','a') as slot:
            print('Waiting for preparation slot; run='+str(run),flush=True);fcntl.flock(slot,fcntl.LOCK_EX);prepare(roots,run);runtime(run)
        if a.phase=='prepare':return 0
        cmd=[sys.executable,__file__,'--phase','compile','--run',str(run),'--memory-mib',str(a.memory_mib)]
        for m in a.root:cmd+=['--root',m]
        for m in a.audit:cmd+=['--audit',m]
        os.execv(sys.executable,cmd)
    return compile_phase(roots,a.audit,run,a.memory_mib)

if __name__=='__main__':
    sys.exit(main())
