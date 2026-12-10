#!/usr/bin/env python3
"""Private source-cone inventory and checked read-only dependency namespace.

No source or producer artifact is modified. Qualification is build acceleration,
never mathematical acceptance. Owned roots are intentionally excluded.
"""
from __future__ import annotations
import argparse, hashlib, json, os, pathlib, subprocess, sys, time
from import_parser import imports

BASE = pathlib.Path('/home/agent/jain-440d')
REPO = BASE/'repo'
BUILD = BASE/'build-resume'
NS = BUILD/'namespace'
RUNTIME = pathlib.Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain')
PACKAGES = pathlib.Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
UPSTREAM = pathlib.Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/integration-graph-ecde03ad/source')
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
PREFIX = {'Mathlib':'mathlib','TauCeti':'TauCeti','Aesop':'aesop','Batteries':'batteries',
          'Qq':'Qq','Plausible':'plausible','LeanSearchClient':'LeanSearchClient',
          'ProofWidgets':'proofwidgets','ImportGraph':'importGraph','Cli':'Cli'}
DONORS = [pathlib.Path('/workspace/library-files/jain-1d3d-private-build/qualification.json'),
          pathlib.Path('/workspace/library-files/jain-b376-build/qualification.json')]
PRODUCER=pathlib.Path('/workspace/library-files/jain-39a2-intermediate-cache/hosted-packets/hosted-0ac9/evidence')
BODIES=pathlib.Path('/workspace/library-files/jain-39a2-intermediate-cache/recovery/bodies/.lake/build/lib/lean')
HASHES = {}

def sha(path):
    p = pathlib.Path(path).resolve(strict=True)
    st = p.stat()
    key = (str(p),st.st_size,st.st_mtime_ns,st.st_ctime_ns)
    if key not in HASHES:
        h=hashlib.sha256()
        with p.open('rb') as f:
            for block in iter(lambda:f.read(1024*1024),b''): h.update(block)
        HASHES[key]=h.hexdigest()
    return HASHES[key]

def write(path, data):
    path=pathlib.Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_suffix(path.suffix+'.tmp')
    tmp.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n'); tmp.replace(path)

def source(module):
    rel=pathlib.Path(*module.split('.')).with_suffix('.lean'); top=module.split('.')[0]
    if top=='JainFirst':
        p=REPO/rel
        if p.is_file():return p
        if module.startswith('JainFirst.Unconditional.ContinuationEquationContinuity.'):
            return UPSTREAM/rel
        return p
    if top in PREFIX:return PACKAGES/PREFIX[top]/rel
    return RUNTIME/'src/lean'/rel

def graph(roots):
    result={};missing={}
    def visit(m):
        if m in result or m in missing or m.split('.')[0] not in {'JainFirst',*PREFIX}:return
        p=source(m)
        if not p.is_file():missing[m]=str(p);return
        result[m]=imports(p)
        for d in result[m]:visit(d)
    for m in roots:visit(m)
    return result,missing

def closed(candidates,g):
    candidates=set(candidates)
    while True:
        bad={m for m in candidates if any(d in g and d not in candidates for d in g[m])}
        if not bad:return candidates
        candidates-=bad

def input_source(original):
    if '/.lake/packages/' in original:return PACKAGES/original.split('/.lake/packages/',1)[1]
    if '/src/lean/' in original:return RUNTIME/'src/lean'/original.split('/src/lean/',1)[1]
    if '/JainFirst/' in original:return source('JainFirst.'+original.split('/JainFirst/',1)[1][:-5].replace('/','.'))
    raise ValueError('Unrecognized producer source input: '+original)

def primitive_candidates(g,hashes,metadata):
    archive=json.loads((PRODUCER/'manifest.json').read_bytes())
    for name in ['control/source-graph.json','control/provenance.json','control/native-hydration.json','run/strict-inherited.json']:
        assert sha(PRODUCER/name)==archive['files'][name]['sha256'],name
        metadata[str(PRODUCER/name)]=sha(PRODUCER/name)
    provenance=json.loads((PRODUCER/'control/provenance.json').read_bytes())
    assert provenance['identity']['compiler_sha256']==COMPILER
    for f,h in provenance['identity']['configuration'].items():assert sha(REPO/f)==h,f
    hydration=json.loads((PRODUCER/'control/native-hydration.json').read_bytes())
    assert hydration['exit_code']==0 and not hydration['project_compilation_permitted']
    assert '--no-build' in hydration['command'] and '--rehash' in hydration['command']
    raw=json.loads((PRODUCER/'control/source-graph.json').read_bytes())
    borrowed=json.loads((PRODUCER/'run/strict-inherited.json').read_bytes())
    assert borrowed['inputs_stable'] is True
    recorded={p.split('/strict/',1)[1]:v['sha256'] for p,v in borrowed['borrowed'].items()}
    result={}
    for m,ds in g.items():
        row=raw['modules'].get(m)
        if row is None or row['source_sha256']!=hashes[m]:continue
        assert sorted(row['project_imports'])==sorted(d for d in ds if d.startswith('JainFirst.')),m
        if not all(input_source(p).is_file() and sha(input_source(p))==h for p,h in row['source_inputs'].items()):continue
        rel=m.replace('.','/')
        if not all((BODIES/(rel+s)).is_file() and rel+s in recorded for s in SUFFIXES):continue
        result[m]={'source_sha256':hashes[m],
          'outputs':{s:{'path':str(BODIES/(rel+s)),'sha256':recorded[rel+s]} for s in SUFFIXES},
          'donor_metadata':str(PRODUCER/'control/source-graph.json'),
          'producer':'source-graph-and-native-lake-no-build-rehash',
          'producer_source_inputs':row['source_inputs']}
    return result

def main():
    ap=argparse.ArgumentParser();ap.add_argument('roots',nargs='+')
    ap.add_argument('--name',default='survey');ap.add_argument('--admit',action='store_true')
    ap.add_argument('--dependency-only',action='store_true');args=ap.parse_args()
    g,missing=graph(args.roots); hashes={m:sha(source(m)) for m in g}
    rows={}; metadata={};reasons={}
    for donor in DONORS:
        data=json.loads(donor.read_bytes()); assert data['compiler_sha256']==COMPILER
        metadata[str(donor)]=sha(donor)
        for m,row in data['modules'].items():
            if m not in g or m in rows:continue
            if row['source_sha256']!=hashes[m]:reasons[m]='source differs from donor';continue
            if sorted(data['graph'].get(m,[]))!=sorted(g[m]):
                reasons[m]='imports differ from donor';continue
            if set(row['outputs'])!=set(SUFFIXES):reasons[m]='incomplete output components';continue
            if not all(pathlib.Path(v['path']).is_file() for v in row['outputs'].values()):
                reasons[m]='donor output absent';continue
            rows[m]={**row,'donor_metadata':str(donor)}
        del data
    for m,row in primitive_candidates(g,hashes,metadata).items():
        if m not in rows:rows[m]=row
    # A cached module may only be retained when every current imported module is
    # in the same source-identical closed candidate family.
    candidates=closed(rows,g)
    for m in set(rows)-candidates:reasons[m]='not in source-identical closed donor cone'
    if args.dependency_only:candidates-=set(args.roots)
    report={'schema':'jain-440d-source-cone-survey/v1',
      'acceptance':'dependency acceleration only; no owned-root or mathematical acceptance',
      'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=REPO,text=True).strip(),
      'roots':args.roots,'source_paths':{m:str(source(m)) for m in g},'graph':g,
      'source_sha256':hashes,'missing_sources':missing,'donor_metadata_sha256':metadata,
      'candidate_count':len(candidates),'module_count':len(g),
      'project_count':sum(m.startswith('JainFirst.') for m in g),
      'candidate_project_count':sum(m.startswith('JainFirst.') for m in candidates),
      'uncached':{m:reasons.get(m,'not in donor inventories') for m in g if m not in candidates},
      'compiler_sha256':sha(RUNTIME/'bin/lean'),'admitted':False}
    assert report['compiler_sha256']==COMPILER
    write(BUILD/(args.name+'-source-cone.json'),report)
    print(json.dumps({k:report[k] for k in ['module_count','project_count','candidate_count','candidate_project_count','missing_sources']}) ,flush=True)
    print(json.dumps({'uncached_project':[m for m in report['uncached'] if m.startswith('JainFirst.')]}),flush=True)
    if args.admit:
        # Compare the exact pinned package commits before opening cached bodies.
        locked=json.loads((REPO/'lake-manifest.json').read_bytes())['packages']
        package_revisions={}
        for p in locked:
            actual=subprocess.check_output(['git','rev-parse','HEAD'],cwd=PACKAGES/p['name'],text=True).strip()
            assert actual==p['rev'],p['name'];package_revisions[p['name']]=actual
            assert not subprocess.check_output(['git','status','--porcelain','-uno'],cwd=PACKAGES/p['name'],text=True),p['name']
        verified={}
        for i,m in enumerate(sorted(candidates),1):
            row=rows[m]
            for suffix,item in row['outputs'].items():
                p=pathlib.Path(item['path']).resolve(strict=True)
                assert sha(p)==item['sha256'],(m,suffix)
                dst=NS/(m.replace('.','/')+suffix);dst.parent.mkdir(parents=True,exist_ok=True)
                if dst.exists() or dst.is_symlink():
                    assert dst.is_symlink() and sha(dst)==item['sha256'],str(dst)
                else:dst.symlink_to(p)
            verified[m]=row
            if i%1000==0:print(json.dumps({'verified_dependency_modules':i}),flush=True)
        report.update(admitted=True,modules=verified,package_revisions=package_revisions)
        write(BUILD/(args.name+'-qualification.json'),report)
        print(json.dumps({'admitted':len(verified),'namespace':str(NS)}),flush=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
