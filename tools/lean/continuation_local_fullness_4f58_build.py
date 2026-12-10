#!/usr/bin/env python3
"""Continuation local fullness: source-qualified dependency reuse and diagnostics.

Adapted from the preserved b376 source-qualification controller; common
ci.py and lean_gate.py remain unchanged. This consumes preserved producer
inventories without modifying them. A passed
diagnostic is compiler progress only; scoped fresh root and axiom acceptance are
separate. No cache directories or mathematical source files are overwritten.
"""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time

import re

def imports(path):
    # Imports are in the initial header. Skip nested comments while reading only
    # that header; strings in subsequent declarations cannot create false edges.
    s = path.read_text()
    result, i = [], 0
    while i < len(s):
        while i < len(s) and s[i].isspace():
            i += 1
        if s.startswith('--', i):
            end = s.find('\n', i)
            i = len(s) if end < 0 else end+1
            continue
        if s.startswith('/-', i):
            depth = 1
            i += 2
            while depth:
                opening,closing = s.find('/-',i),s.find('-/',i)
                if closing < 0:
                    raise ValueError(f'Unterminated comment: {path}')
                if 0 <= opening < closing:
                    depth += 1
                    i = opening+2
                else:
                    depth -= 1
                    i = closing+2
            continue
        end = s.find('\n', i)
        if end < 0:
            end = len(s)
        line = s[i:end].split('--',1)[0].strip()
        i = end+1
        if not line or line in {'module', 'prelude'}:
            continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(.+)', line)
        if m:
            for token in m.group(1).split():
                if token == 'all':
                    continue
                if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", token):
                    raise ValueError(f'Unrecognized import token {token!r}: {path}')
                if token not in result:
                    result.append(token)
        else:
            # Lean imports form the initial header; later strings may contain
            # text that happens to begin with the word "import".
            break
    return result


ROOTS = ['JainFirst.Pairwise.NativeSelectedContinuationRegularityData',
         'JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit',
         'JainFirst.Analysis.NativeCurveLocalFullness']
OWNED_PREFIX = 'JainFirst.Unconditional.ContinuationLocalFullness.'

REPO = Path(__file__).resolve().parents[2]
BUILD = Path(os.environ.get('JAIN_4F58_BUILD', '/home/agent/jain-4f58/build'))
NS = BUILD/'namespace'
RUNTIME = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain')
LEAN = RUNTIME/'bin/lean'
PACKAGES = Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages')
PRODUCER = Path('/workspace/library-files/jain-39a2-intermediate-cache/hosted-packets/hosted-0ac9')
BODIES = Path('/workspace/library-files/jain-39a2-intermediate-cache/recovery/bodies/.lake/build/lib/lean')
EXTERNAL = Path('/workspace/scratch/c70ead4e90cf/lean-build/area-certificate-metadata/provenance/external-artifacts.json')
EXTERNAL_SHA = 'de2a5497c5225def49e8577e556c801da2a416b132b1e8dca693bcd79e145f3a'
COMPILER_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
RUNTIME_AUTH = Path('/workspace/scratch/c70ead4e90cf/lean-build/runtime-authentication.json')
RUNTIME_AUTH_SHA = '0110afd45f743f85e7e5bb1a5ad52406524157d9e74766efc054ec3c56a8b31d'
PRODUCER_MANIFEST_SHA = '9039886e9de6ee88bcc85a40200ea0170920caa40da14abb5064c9850f57491b'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
PREFIX = {'Mathlib':'mathlib','TauCeti':'TauCeti','Aesop':'aesop','Batteries':'batteries',
          'Qq':'Qq','Plausible':'plausible','LeanSearchClient':'LeanSearchClient',
          'ProofWidgets':'proofwidgets','ImportGraph':'importGraph','Cli':'Cli'}
HASHES = {}

def load_measured_hashes():
    path=BUILD/'measured-file-hashes.json'
    if path.is_file():
        value=json.loads(path.read_bytes())
        if value.get('schema')=='jain-4f58-measured-file-hashes/v1':
            for name,(stamp,digest) in value['files'].items():
                if len(stamp)==5 and len(digest)==64:
                    HASHES[name]=(tuple(stamp),digest)

def save_measured_hashes():
    write(BUILD/'measured-file-hashes.json',
          {'schema':'jain-4f58-measured-file-hashes/v1',
           'scope':'content hash memoization keyed by device/inode/size/mtime_ns/ctime_ns; not proof evidence',
           'files':HASHES})

def sha(path):
    p = Path(path).resolve(strict=True)
    s = p.stat()
    stamp = (s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    key = str(p)
    if key not in HASHES or HASHES[key][0] != stamp:
        h = hashlib.sha256()
        with p.open('rb') as f:
            for block in iter(lambda:f.read(1024*1024),b''):
                h.update(block)
        HASHES[key] = (stamp,h.hexdigest())
    return HASHES[key][1]

def write(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    temp = path.with_suffix(path.suffix+'.tmp')
    temp.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    temp.replace(path)

def source(module):
    rel = Path(*module.split('.')).with_suffix('.lean')
    top = module.split('.')[0]
    if top == 'JainFirst':
        return REPO/rel
    if top in PREFIX:
        return PACKAGES/PREFIX[top]/rel
    return RUNTIME/'src/lean'/rel

def graph(roots):
    result = {}
    def visit(m):
        if m in result or m.split('.')[0] not in {'JainFirst',*PREFIX}:
            return
        p = source(m)
        if not p.is_file():
            raise ValueError(f'Missing source {m}: {p}')
        result[m] = imports(p)
        for d in result[m]:
            visit(d)
    for m in roots:
        visit(m)
    return result

def remap_source(original):
    if '/.lake/packages/' in original:
        return PACKAGES/original.split('/.lake/packages/',1)[1]
    if '/src/lean/' in original:
        return RUNTIME/'src/lean'/original.split('/src/lean/',1)[1]
    if '/JainFirst/' in original:
        return REPO/'JainFirst'/original.split('/JainFirst/',1)[1]
    raise ValueError(f'Unrecognized source input {original}')

def link(relative, actual):
    dst = NS/relative
    dst.parent.mkdir(parents=True,exist_ok=True)
    actual = Path(actual).resolve(strict=True)
    if dst.exists() or dst.is_symlink():
        if not dst.is_symlink() or dst.resolve() != actual:
            raise ValueError(f'Refusing to overwrite existing output: {dst}')
    else:
        dst.symlink_to(actual)

def verify_runtime():
    if sha(RUNTIME_AUTH) != RUNTIME_AUTH_SHA:
        raise ValueError('Pinned official runtime inventory changed')
    original = json.loads(RUNTIME_AUTH.read_bytes())
    assert original['status']=='passed' and not original['errors']
    assert original['compiler_sha256']==COMPILER_SHA
    assert original['archive_sha256']=='2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
    assert sha(original['provider_metadata'])==original['provider_sha256']
    verified,omitted={},[]
    for relative,row in original['files'].items():
        path=RUNTIME/relative
        if not path.exists():
            if (Path(relative).suffix in {'.a','.o'}
                or (relative.startswith('bin/') and Path(relative).name not in {'lean','lake'})
                or relative=='share/lean/lean.mk'):
                omitted.append(relative)
                continue
            raise ValueError('Missing required official runtime member: '+relative)
        if row['kind']=='symlink':
            assert path.is_symlink() and os.readlink(path)==row['target'],relative
        else:
            assert path.is_file() and not path.is_symlink() and path.stat().st_size==row['bytes'],relative
        assert sha(path)==row['sha256'],relative
        verified[relative]={'path':str(path),'sha256':row['sha256'],'kind':row['kind']}
    extras=[str(p.relative_to(RUNTIME)) for p in RUNTIME.rglob('*')
            if p.is_file() and str(p.relative_to(RUNTIME)) not in original['files']
            and p.name!='official-release-extraction.json']
    assert not extras,extras
    report={'schema':'jain-4f58-official-runtime-recheck/v1','status':'passed',
            'acceptance':'compiler-distribution identity only',
            'original_inventory_sha256':sha(RUNTIME_AUTH),
            'official_archive_sha256':original['archive_sha256'],
            'provider_metadata_sha256':original['provider_sha256'],
            'verified':verified,'omitted_nonruntime_static_or_auxiliary_files':omitted}
    write(BUILD/'runtime-qualification.json',report)
    print(f'Official runtime members rechecked: {len(verified)}; omitted static/auxiliary members: {len(omitted)}',flush=True)
    return report

def prepare(roots):
    assert sha(LEAN) == COMPILER_SHA
    runtime_report=verify_runtime()
    assert sha(EXTERNAL) == EXTERNAL_SHA
    if sha(PRODUCER/'evidence/manifest.json') != PRODUCER_MANIFEST_SHA:
        raise ValueError('Pinned producer manifest changed')
    archive = json.loads((PRODUCER/'evidence/manifest.json').read_bytes())
    needed_metadata = ['control/source-graph.json','control/provenance.json',
                       'control/native-hydration.json','run/strict-inherited.json']
    for relative in needed_metadata:
        assert sha(PRODUCER/'evidence'/relative) == archive['files'][relative]['sha256'], relative
    native = json.loads((PRODUCER/'evidence/control/source-graph.json').read_bytes())
    provenance = json.loads((PRODUCER/'evidence/control/provenance.json').read_bytes())
    hydration = json.loads((PRODUCER/'evidence/control/native-hydration.json').read_bytes())
    borrowed = json.loads((PRODUCER/'evidence/run/strict-inherited.json').read_bytes())
    assert provenance['identity']['compiler_sha256'] == COMPILER_SHA
    assert hydration['exit_code'] == 0 and not hydration['project_compilation_permitted']
    assert '--no-build' in hydration['command'] and '--rehash' in hydration['command']
    assert borrowed['inputs_stable'] is True
    for f,h in provenance['identity']['configuration'].items():
        assert sha(REPO/f) == h, f
    locked = json.loads((REPO/'lake-manifest.json').read_bytes())['packages']
    for package in locked:
        head = subprocess.check_output(['git','rev-parse','HEAD'],cwd=PACKAGES/package['name'],text=True,
            env={**os.environ,'GIT_OPTIONAL_LOCKS':'0'}).strip()
        assert head == package['rev'], package['name']
        dirty = subprocess.check_output(['git','status','--porcelain','-uno'],cwd=PACKAGES/package['name'],text=True,
            env={**os.environ,'GIT_OPTIONAL_LOCKS':'0'})
        assert not dirty, package['name']
    g = graph(roots)
    recorded = {p.split('/strict/',1)[1]:v['sha256'] for p,v in borrowed['borrowed'].items()}
    candidates = set()
    project = {m:ds for m,ds in g.items() if m.startswith('JainFirst.')}
    external = {m:ds for m,ds in g.items() if not m.startswith('JainFirst.')}
    excluded = {}
    for m,ds in project.items():
        if m.startswith(OWNED_PREFIX):
            excluded[m] = "owned implementation root reserved for fresh elaboration"
            continue
        row = native['modules'].get(m)
        rel = m.replace('.','/')
        if not row or sha(source(m)) != row['source_sha256']:
            excluded[m] = 'not in source-identical producer graph'
            continue
        if sorted(row['project_imports']) != sorted(d for d in ds if d.startswith('JainFirst.')):
            raise ValueError('Import graph disagreement: '+m)
        if not all((BODIES/(rel+s)).is_file() and rel+s in recorded for s in SUFFIXES):
            excluded[m] = 'missing recorded output body'
            continue
        mismatched = [original for original,h in row['source_inputs'].items()
                      if not remap_source(original).is_file() or sha(remap_source(original)) != h]
        if mismatched:
            excluded[m] = 'producer direct source inputs differ: ' + ', '.join(mismatched)
            continue
        if any((NS/(rel+s)).exists() and not (NS/(rel+s)).is_symlink() for s in SUFFIXES):
            excluded[m] = 'private fresh compiler outputs retained without replacement'
            continue
        candidates.add(m)
    while True:
        bad = {m for m in candidates if any(d.startswith('JainFirst.') and d not in candidates for d in g[m])}
        if not bad:
            break
        for m in bad:
            excluded[m] = 'producer dependency missing from coherent reusable namespace'
        candidates -= bad
    files,qualified = {},{}
    for number,m in enumerate(sorted(candidates),1):
        rel = m.replace('.','/')
        outputs = {}
        for suffix in SUFFIXES:
            p = BODIES/(rel+suffix)
            expected = recorded[rel+suffix]
            assert sha(p) == expected,(m,suffix)
            files[str(p)] = expected
            outputs[suffix] = {'path':str(p),'sha256':expected}
        qualified[m] = {'source_sha256':sha(source(m)),'outputs':outputs,
                        'producer':'source-graph-and-native-lake-no-build-rehash',
                        'producer_source_inputs':native['modules'][m]['source_inputs']}
        if number%500 == 0:
            print(f'Qualified project candidates {number}/{len(candidates)}',flush=True)
    extmeta = json.loads(EXTERNAL.read_bytes())
    external_missing = []
    for number,m in enumerate(sorted(external),1):
        row = extmeta.get(m)
        if row is None:
            external_missing.append({'module':m,'reason':'not in authenticated external inventory'})
            continue
        assert sha(source(m)) == row['source_sha256'],m
        outputs = {}
        for suffix in SUFFIXES:
            item = row['artifacts'][suffix]
            p = PACKAGES/item['path'].split('/.lake/packages/',1)[1]
            if not p.is_file():
                external_missing.append({'module':m,'reason':'missing external body','path':str(p)})
                break
            assert sha(p) == item['sha256'],(m,suffix)
            files[str(p)] = item['sha256']
            outputs[suffix] = {'path':str(p),'sha256':item['sha256']}
        if len(outputs)==6:
            qualified[m] = {'source_sha256':row['source_sha256'],'outputs':outputs,
                            'producer':'authenticated-pinned-external-inventory'}
        if number%1000 == 0:
            print(f'Qualified external candidates {number}/{len(external)}',flush=True)
    report = {'schema':'jain-4f58-private-dependency-qualification/v1',
              'acceptance':'dependency acceleration only; no fresh root or mathematical acceptance',
              'roots':roots,
              'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=REPO,text=True).strip(),
              'compiler_sha256':COMPILER_SHA,'producer_workflow':provenance['workflow'],
              'producer_proof_commit':provenance['proof_commit'],
              'metadata_sha256':{str(PRODUCER/'evidence'/f):archive['files'][f]['sha256'] for f in needed_metadata},
              'external_inventory_sha256':EXTERNAL_SHA,'project_count':len(project),
              'runtime_qualification_sha256':sha(BUILD/'runtime-qualification.json'),
              'qualified_project_count':len(candidates),'external_count':len(external),
              'excluded':excluded,'external_missing':external_missing,'modules':qualified,
              'files_sha256':files,'graph':g,
              'all_source_sha256':{m:sha(source(m)) for m in g}}
    write(BUILD/'qualification.json',report)
    if external_missing:
        print(json.dumps({'external_missing':external_missing[:30],'count':len(external_missing)},indent=2))
        return 2
    for m,row in qualified.items():
        for suffix,item in row['outputs'].items():
            link(m.replace('.','/')+suffix,item['path'])
    print(json.dumps({'qualified_project':len(candidates),'external':len(external),
                      'remaining_project':len(project)-len(candidates),'namespace':str(NS)},indent=2),flush=True)
    return 0

def diagnostic_recipe_matches(module, row):
    """Bind a receipt to this exact module, six outputs and compiler recipe."""
    stem = NS / module.replace('.', '/')
    command = row.get('command', [])
    if len(command) != 9 or not re.fullmatch(r'-M[1-9][0-9]*', command[3]):
        return False
    expected = [str(LEAN), '-DwarningAsError=true', '-j1', command[3],
                '-o', str(stem) + '.olean', '-i', str(stem) + '.ilean', str(source(module))]
    return (row.get('module') == module and command == expected
            and set(row.get('outputs_sha256', {})) == {str(stem) + suffix for suffix in SUFFIXES})


def compile_roots(roots, memory, keep_going=False, max_new_dependencies=12):
    qualification = json.loads((BUILD/'qualification.json').read_bytes())
    assert not qualification['external_missing']
    assert sha(LEAN)==COMPILER_SHA
    g = graph(roots)
    missing = [m for m in g if m.startswith('JainFirst.')
               and not m.startswith(OWNED_PREFIX)
               and m not in qualification['modules']
               and not (BUILD/'receipts'/(m+'.json')).is_file()]
    if len(missing) > max_new_dependencies:
        raise ValueError(f'Cold dependency guard: {len(missing)} new project dependencies exceed '
                         f'{max_new_dependencies}; inspect qualification before increasing the cap')
    ordered,seen = [],set()
    def visit(m):
        if m in seen or m not in g:
            return
        seen.add(m)
        for d in g[m]:
            visit(d)
        ordered.append(m)
    for root in roots:
        visit(root)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(NS)
    env['LEAN_SRC_PATH'] = os.pathsep.join([str(REPO),*[str(PACKAGES/name) for name in PREFIX.values()],str(RUNTIME/'src/lean')])
    env['PATH'] = str(RUNTIME/'bin')+os.pathsep+env.get('PATH','')
    passed,failed = set(),[]
    for m in ordered:
        if (BUILD/'pause-requested').exists():
            write(BUILD/'paused.json',{'next_module':m,'passed_count':len(passed),
                                     'failed':failed,'reason':'explicit pause marker'})
            return 3
        q = qualification['modules'].get(m)
        stem = NS/m.replace('.','/')
        recpath = BUILD/'receipts'/(m+'.json')
        if q:
            if sha(source(m))!=q['source_sha256']:
                raise ValueError('Qualified source changed: '+m)
            for suffix,item in q['outputs'].items():
                actual = Path(str(stem)+suffix)
                if not actual.is_file() or sha(actual)!=item['sha256']:
                    raise ValueError('Qualified output changed: '+str(actual))
            passed.add(m)
            continue
        blocked = [d for d in g[m] if d in g and d not in passed]
        if blocked:
            failed.append(m)
            write(recpath,{'module':m,'status':'blocked-by-failed-dependency','blocked':blocked})
            continue
        if not m.startswith('JainFirst.'):
            raise ValueError('Missing qualified external module: '+m)
        src = source(m)
        if recpath.is_file():
            old = json.loads(recpath.read_bytes())
            if (diagnostic_recipe_matches(m,old)
                and old.get('status')=='passed' and old.get('exit_code')==0
                and old.get('inputs_stable') is True
                and old.get('compiler_sha256')==COMPILER_SHA
                and '-DwarningAsError=true' in old.get('command',[])
                and old.get('command',[None])[0]==str(LEAN)
                and (BUILD/'logs'/(m+'.log')).is_file()
                and sha(BUILD/'logs'/(m+'.log'))==old.get('log_sha256')
                and old['source_sha256']==sha(src)
                and all(Path(p).is_file() and sha(p)==h for p,h in old['imports_sha256'].items())
                and all(Path(p).is_file() and sha(p)==h for p,h in old['outputs_sha256'].items())):
                passed.add(m)
                continue
            previous_log = BUILD/'logs'/(m+'.log')
            history = BUILD/'history'/str(time.time_ns())
            history.mkdir(parents=True,exist_ok=False)
            shutil.copyfile(recpath,history/recpath.name)
            if previous_log.is_file():
                shutil.copyfile(previous_log,history/previous_log.name)
        if any(Path(str(stem)+s).is_symlink() for s in SUFFIXES):
            raise ValueError('Refusing to overwrite an inherited output: '+m)
        stem.parent.mkdir(parents=True,exist_ok=True)
        depcmd = [str(LEAN),'--deps',str(src)]
        depresult = subprocess.run(depcmd,cwd=REPO,env=env,text=True,capture_output=True)
        if depresult.returncode:
            raise ValueError(depresult.stdout+depresult.stderr)
        depfiles = set()
        for line in depresult.stdout.splitlines():
            p = Path(line)
            if not p.is_absolute():
                p = REPO/p
            if not p.is_file():
                raise ValueError(f'Missing imported output for {m}: {p}')
            depfiles.add(p)
            if p.suffix=='.olean':
                for suffix in SUFFIXES:
                    qpath=Path(str(p)[:-6]+suffix)
                    if qpath.is_file():
                        depfiles.add(qpath)
        inputs={str(p):sha(p) for p in sorted(depfiles)}
        started=time.time()
        log=BUILD/'logs'/(m+'.log')
        log.parent.mkdir(parents=True,exist_ok=True)
        overrides_path = BUILD/'memory-overrides.json'
        overrides = json.loads(overrides_path.read_bytes()) if overrides_path.is_file() else {}
        effective_memory = overrides.get(m,memory)
        command=[str(LEAN),'-DwarningAsError=true','-j1',f'-M{effective_memory}',
                 '-o',str(stem)+'.olean','-i',str(stem)+'.ilean',str(src)]
        before=sha(src)
        driver_before=sha(Path(__file__).resolve())
        write(BUILD/'active.json',{'module':m,'command':command,'started_unix':started,'log':str(log)})
        print('COMPILE '+m,flush=True)
        # Keep one shared compiler slot across all cooperating checkouts.
        with Path('/home/agent/jain-shared-lean-slots/0').open('a') as slot:
            fcntl.flock(slot, fcntl.LOCK_EX)
            with log.open('w') as stream:
                proc=subprocess.run(command,cwd=REPO,env=env,stdout=stream,stderr=subprocess.STDOUT,
                                    pass_fds=(slot.fileno(),))
        driver_after=sha(Path(__file__).resolve())
        stable=(sha(src)==before and all(sha(p)==h for p,h in inputs.items())
                and driver_before==driver_after)
        outputs={str(Path(str(stem)+s)):sha(Path(str(stem)+s)) for s in SUFFIXES if Path(str(stem)+s).is_file()}
        success=proc.returncode==0 and stable and len(outputs)==6
        receipt={'module':m,'status':'passed' if success else 'failed','exit_code':proc.returncode,
                 'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=REPO,text=True).strip(),
                 'source_sha256':before,'compiler_sha256':COMPILER_SHA,'command':command,
                 'driver_sha256_before':driver_before,'driver_sha256_after':driver_after,
                 'imports_sha256':inputs,'outputs_sha256':outputs,'inputs_stable':stable,
                 'started_unix':started,'elapsed_seconds':time.time()-started,
                 'child_peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                 'log_sha256':sha(log),'acceptance':'strict compiler diagnostic only; independent root and original-contract review still required'}
        write(recpath,receipt)
        write(BUILD/'latest.json',{'module':m,'status':receipt['status'],'receipt':str(recpath),'log':str(log)})
        print(f'{receipt["status"].upper()} {m} {receipt["elapsed_seconds"]:.1f}s',flush=True)
        if success:
            passed.add(m)
        else:
            failed.append(m)
            print(log.read_text()[-12000:],flush=True)
            if not keep_going:
                break
    write(BUILD/'build-summary.json',{'requested':roots,'passed_count':len(passed),'failed':failed,
                                    'complete':all(m in passed for m in roots)})
    return 0 if all(m in passed for m in roots) else 1

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=['prepare','build'])
    parser.add_argument('roots',nargs='*')
    parser.add_argument('--memory-mib',type=int,default=3500)
    parser.add_argument('--keep-going',action='store_true')
    parser.add_argument('--max-new-dependencies',type=int,default=12)
    args=parser.parse_args()
    BUILD.mkdir(parents=True,exist_ok=True)
    with (BUILD/'compile.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        load_measured_hashes()
        try:
            if args.mode=='prepare':
                return prepare(args.roots or ROOTS)
            return compile_roots(args.roots or ROOTS,args.memory_mib,args.keep_going,args.max_new_dependencies)
        finally:
            save_measured_hashes()

if __name__=='__main__':
    sys.exit(main())
