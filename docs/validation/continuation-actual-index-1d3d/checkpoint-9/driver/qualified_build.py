#!/usr/bin/env python3
"""Private source-qualified dependency reuse and strict Lean diagnostics.

This consumes preserved producer inventories without modifying them. A passed
diagnostic is compiler progress only; scoped fresh root and axiom acceptance are
separate. No cache directories or mathematical source files are overwritten.
"""
from __future__ import annotations

import argparse
from collections import OrderedDict
import fcntl
import gc
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time

from dependency_scout import imports, ROOTS
from streaming_state import qualification as stream_qualification, StatHashIndex

REPO = Path('/home/agent/jain-1d3d/main-repo')
BUILD = Path('/home/agent/jain-1d3d/build')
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
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
PREFIX = {'Mathlib':'mathlib','TauCeti':'TauCeti','Aesop':'aesop','Batteries':'batteries',
          'Qq':'Qq','Plausible':'plausible','LeanSearchClient':'LeanSearchClient',
          'ProofWidgets':'proofwidgets','ImportGraph':'importGraph','Cli':'Cli'}
HASHES = OrderedDict()
HASH_LIMIT = 4096
HASH_INDEX = None
DRIVER_SHA = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
STREAMING_HELPER_SHA = hashlib.sha256(Path(__file__).with_name('streaming_state.py').read_bytes()).hexdigest()
SHARED_SLOTS = Path('/home/agent/jain-shared-lean-slots')

def resource_environment():
    paths=['/proc/self/cgroup','/proc/self/limits',
           '/sys/fs/cgroup/memory.max','/sys/fs/cgroup/memory.high',
           '/sys/fs/cgroup/memory.current','/sys/fs/cgroup/memory.events',
           '/sys/fs/cgroup/memory.events.local','/sys/fs/cgroup/memory.stat']
    result={}
    for name in paths:
        try:
            result[name]=Path(name).read_text()
        except OSError as error:
            result[name]={'unavailable':str(error)}
    return result

def process_observation(process, started):
    """Measure the child from its parent's PID namespace while it is alive."""
    result = {'pid':process.pid,'driver_pid':os.getpid(),'observed_unix':time.time(),
              'elapsed_seconds':time.time()-started,'poll_exit_code':process.poll()}
    try:
        result['driver_status']={line.split(':',1)[0]:line.split(':',1)[1].strip()
                                for line in Path('/proc/self/status').read_text().splitlines()
                                if line.startswith(('VmRSS:','VmHWM:','VmSwap:','VmSize:','Threads:'))}
    except OSError as error:
        result['driver_status_unavailable']=str(error)
    root = Path('/proc')/str(process.pid)
    try:
        fields=(root/'stat').read_text().split()
        ticks=os.sysconf('SC_CLK_TCK')
        result.update(cpu_user_seconds=int(fields[13])/ticks,
                      cpu_system_seconds=int(fields[14])/ticks,
                      state=fields[2],minor_faults=int(fields[9]),major_faults=int(fields[11]))
        for line in (root/'status').read_text().splitlines():
            if line.startswith(('VmRSS:','VmHWM:','VmSwap:','Threads:')):
                name,value=line.split(':',1)
                result[name]=value.strip()
        result['io']=(root/'io').read_text()
        result['child_cgroup']=(root/'cgroup').read_text()
    except (OSError,ValueError,IndexError) as error:
        result['process_metrics_unavailable']=str(error)
    try:
        result['MemAvailable']=next(x for x in Path('/proc/meminfo').read_text().splitlines()
                                    if x.startswith('MemAvailable:'))
    except (OSError,StopIteration):
        pass
    return result

def load_measured_hashes():
    global HASH_INDEX
    startup_mark('stat-index-start')
    paths=[BUILD/'measured-file-hashes.json',*sorted((BUILD/'measured-file-hashes-fragments').glob('*.json'))]
    HASH_INDEX=StatHashIndex(BUILD/'stat-file-hashes.sqlite',paths,startup_mark)
    write(BUILD/'stat-index-binding.json',HASH_INDEX.summary)
    startup_mark('stat-index-ready',indexed_rows=HASH_INDEX.summary['indexed_rows'],
                 reused_existing_index=HASH_INDEX.summary['reused_existing_index'])

def save_measured_hashes():
    if HASH_INDEX is not None:
        HASH_INDEX.commit()

def driver_observation():
    result={'pid':os.getpid(),'observed_unix':time.time()}
    result['status']={line.split(':',1)[0]:line.split(':',1)[1].strip()
                      for line in Path('/proc/self/status').read_text().splitlines()
                      if line.startswith(('VmRSS:','VmHWM:','VmSwap:','VmSize:','Threads:'))}
    result['memory']={line.split(':',1)[0]:line.split(':',1)[1].strip()
                      for line in Path('/proc/meminfo').read_text().splitlines()
                      if line.startswith(('MemAvailable:','Shmem:','SwapTotal:'))}
    result['global_oom_kill']=int(dict(line.split() for line in Path('/proc/vmstat').read_text().splitlines())['oom_kill'])
    return result

def startup_mark(phase, **details):
    observation=driver_observation()
    row={'phase':phase,'driver_sha256':DRIVER_SHA,'streaming_helper_sha256':STREAMING_HELPER_SHA,
         'driver':observation,**details}
    write(BUILD/'startup-phase.json',row)
    print(json.dumps({'phase':phase,'driver_rss':observation['status'].get('VmRSS'),**details}),flush=True)

def flush_measured_hashes():
    """Commit the bounded-memory index and clear the small in-memory LRU."""
    entries=len(HASHES)
    save_measured_hashes()
    HASHES.clear()
    gc.collect()
    return {'entries_committed_or_already_indexed':entries,'entries_retained':len(HASHES),
            'maximum_in_memory_entries':HASH_LIMIT,'index_page_cache_kib':2048,
            'driver_after_clear':driver_observation()}

def sha(path):
    p = Path(path).resolve(strict=True)
    st = p.stat()
    stamp = (st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
    key = str(p)
    cached=HASHES.get(key)
    if cached is not None and cached[0]==stamp:
        HASHES.move_to_end(key)
        return cached[1]
    digest=HASH_INDEX.get(key,stamp) if HASH_INDEX is not None else None
    if digest is None:
        h=hashlib.sha256()
        with p.open('rb') as stream:
            for block in iter(lambda:stream.read(1024*1024),b''):
                h.update(block)
        digest=h.hexdigest()
        if HASH_INDEX is not None:
            HASH_INDEX.put(key,stamp,digest)
    HASHES[key]=(stamp,digest)
    HASHES.move_to_end(key)
    while len(HASHES)>HASH_LIMIT:
        HASHES.popitem(last=False)
    return digest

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
    report={'schema':'jain-1d3d-official-runtime-recheck/v1','status':'passed',
            'acceptance':'compiler-distribution identity only',
            'original_inventory_sha256':sha(RUNTIME_AUTH),
            'official_archive_sha256':original['archive_sha256'],
            'provider_metadata_sha256':original['provider_sha256'],
            'verified':verified,'omitted_nonruntime_static_or_auxiliary_files':omitted}
    write(BUILD/'runtime-qualification.json',report)
    print(f'Official runtime members rechecked: {len(verified)}; omitted static/auxiliary members: {len(omitted)}',flush=True)
    return report

def prepare():
    assert sha(LEAN) == COMPILER_SHA
    runtime_report=verify_runtime()
    assert sha(EXTERNAL) == EXTERNAL_SHA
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
        head = subprocess.check_output(['git','rev-parse','HEAD'],cwd=PACKAGES/package['name'],text=True).strip()
        assert head == package['rev'], package['name']
        dirty = subprocess.check_output(['git','status','--porcelain','-uno'],cwd=PACKAGES/package['name'],text=True)
        assert not dirty, package['name']
    spec=json.loads((REPO/'ci/lean/contributions/continuation-actual-index-20261209-1d3d.json').read_bytes())
    g = graph(ROOTS+spec['roots']+spec['audits'])
    recorded = {p.split('/strict/',1)[1]:v['sha256'] for p,v in borrowed['borrowed'].items()}
    candidates = set()
    project = {m:ds for m,ds in g.items() if m.startswith('JainFirst.')}
    external = {m:ds for m,ds in g.items() if not m.startswith('JainFirst.')}
    excluded = {}
    for m,ds in project.items():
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
        for original,h in row['source_inputs'].items():
            assert sha(remap_source(original)) == h,(m,original)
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
    report = {'schema':'jain-1d3d-private-dependency-qualification/v1',
              'acceptance':'dependency acceleration only; no fresh root or mathematical acceptance',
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

def compile_roots(roots, memory, keep_going=False, private_lock_fd=None, pause_before_admission=False):
    startup_mark('qualification-stream-start')
    qualification,qualification_statistics=stream_qualification(BUILD/'qualification.json',startup_mark)
    startup_mark('qualification-stream-ready',modules=len(qualification),
                 qualification_sha256=qualification_statistics['file_sha256'])
    assert sha(LEAN)==COMPILER_SHA
    startup_mark('source-graph-start')
    g = graph(roots)
    startup_mark('source-graph-ready',modules=len(g))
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
        q = qualification.get(m)
        stem = NS/m.replace('.','/')
        recpath = BUILD/'receipts'/(m+'.json')
        if q:
            if sha(source(m))!=q[0]:
                raise ValueError('Qualified source changed: '+m)
            for suffix,expected in zip(SUFFIXES,q[1]):
                actual = Path(str(stem)+suffix)
                if not actual.is_file() or sha(actual)!=expected:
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
            if (old.get('status')=='passed' and old.get('exit_code')==0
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
        if pause_before_admission:
            pending_source_sha=sha(src)
            flushed=flush_measured_hashes()
            prepared={'status':'prepared-no-compiler-started','module':m,
                      'source_sha256':pending_source_sha,'driver_sha256':DRIVER_SHA,
                      'streaming_helper_sha256':STREAMING_HELPER_SHA,
                      'qualified_modules_retained':len(qualification),
                      'qualification_layout':'one source digest and six output digests per module',
                      'memo_flush':flushed,'lean_dependency_probe_started':False,
                      'lean_proof_compiler_started':False,'requested_roots':roots}
            write(BUILD/'prepared-first-compiler.json',prepared)
            write(BUILD/'active.json',prepared)
            write(BUILD/'paused.json',{'next_module':m,'passed_count':len(passed),'failed':failed,
                                     'reason':'explicit preparation-only admission measurement'})
            print(json.dumps(prepared,indent=2),flush=True)
            return 3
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
        active={'module':m,'command':command,'started_unix':started,'log':str(log),
                'source_sha256':before,'driver_sha256':DRIVER_SHA,
                'streaming_helper_sha256':STREAMING_HELPER_SHA,'status':'starting'}
        write(BUILD/'active.json',active)
        print('WAITING_FOR_SHARED_SLOT '+m,flush=True)
        # Share admission only while this compiler is running. Hashing, receipt
        # validation and dependency/version probes do not hold a peer's slot.
        SHARED_SLOTS.mkdir(parents=True,exist_ok=True)
        admission={'slot':str(SHARED_SLOTS/'0'),'scope':'one proof-elaborating compiler',
                   'requested_unix':time.time()}
        flushed=flush_measured_hashes()
        active.update(status='waiting-for-shared-slot',admission=admission,memo_flush=flushed,
                      waiting_driver=driver_observation())
        write(BUILD/'active.json',active)
        with (SHARED_SLOTS/'0').open('a') as shared:
            while True:
                try:
                    fcntl.flock(shared,fcntl.LOCK_EX|fcntl.LOCK_NB)
                    break
                except BlockingIOError:
                    if (BUILD/'pause-requested').exists():
                        active.update(status='paused-before-compiler-admission')
                        write(BUILD/'active.json',active)
                        write(BUILD/'paused.json',{'next_module':m,'passed_count':len(passed),
                                                 'failed':failed,'reason':'pause requested while awaiting shared slot'})
                        return 3
                    if time.time()-active['waiting_driver']['observed_unix']>=2:
                        active['waiting_driver']=driver_observation()
                        write(BUILD/'active.json',active)
                    time.sleep(0.5)
            started=time.time()
            admission.update(acquired_unix=started,wait_seconds=started-admission['requested_unix'])
            active.update(status='starting',started_unix=started,admission=admission)
            write(BUILD/'active.json',active)
            print('COMPILE '+m,flush=True)
            with log.open('w') as stream:
                inherited_locks=(shared.fileno(),) if private_lock_fd is None else (shared.fileno(),private_lock_fd)
                proc=subprocess.Popen(command,cwd=REPO,env=env,stdout=stream,stderr=subprocess.STDOUT,
                                      pass_fds=inherited_locks)
                try:
                    while proc.poll() is None:
                        active.update(status='running',process=process_observation(proc,started))
                        write(BUILD/'active.json',active)
                        time.sleep(2)
                    proc.wait()
                except BaseException:
                    proc.terminate()
                    try:
                        proc.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()
                    active.update(status='interrupted',process=process_observation(proc,started))
                    write(BUILD/'active.json',active)
                    raise
        admission['released_unix']=time.time()
        stable=sha(src)==before and all(sha(p)==h for p,h in inputs.items())
        outputs={str(Path(str(stem)+s)):sha(Path(str(stem)+s)) for s in SUFFIXES if Path(str(stem)+s).is_file()}
        success=proc.returncode==0 and stable and len(outputs)==6
        receipt={'module':m,'status':'passed' if success else 'failed','exit_code':proc.returncode,
                 'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=REPO,text=True).strip(),
                 'source_sha256':before,'compiler_sha256':COMPILER_SHA,'command':command,
                 'imports_sha256':inputs,'outputs_sha256':outputs,'inputs_stable':stable,
                 'started_unix':started,'elapsed_seconds':time.time()-started,
                 'child_peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                 'child_peak_rss_scope':'maximum observed across completed subprocesses in this driver invocation',
                 'last_running_process_observation':active.get('process'),
                 'driver_sha256':DRIVER_SHA,'streaming_helper_sha256':STREAMING_HELPER_SHA,'shared_admission':admission,
                 'log_sha256':sha(log),'acceptance':'strict compiler diagnostic only; independent root and original-contract review still required'}
        write(recpath,receipt)
        write(BUILD/'latest.json',{'module':m,'status':receipt['status'],'receipt':str(recpath),'log':str(log)})
        active.update(status=receipt['status'],finished_unix=time.time(),exit_code=proc.returncode)
        write(BUILD/'active.json',active)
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
    parser.add_argument('--memory-mib',type=int,default=2500)
    parser.add_argument('--keep-going',action='store_true')
    parser.add_argument('--pause-before-admission',action='store_true',
                        help='verify prerequisites, clear memoization, record driver RSS, and exit before any Lean subprocess')
    args=parser.parse_args()
    BUILD.mkdir(parents=True,exist_ok=True)
    with (BUILD/'compile.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        write(BUILD/'driver-resource-environment.json',
              {'recorded_unix':time.time(),'driver_pid':os.getpid(),
               'shared_worker_slot':str(SHARED_SLOTS/'0'),
               'shared_admission_scope':'one proof-elaborating compiler; released between modules',
               'resource_environment':resource_environment()})
        startup_mark('startup-before-index')
        load_measured_hashes()
        try:
            if args.mode=='prepare':
                return prepare()
            return compile_roots(args.roots or ROOTS,args.memory_mib,args.keep_going,
                                 private_lock_fd=lock.fileno(),pause_before_admission=args.pause_before_admission)
        finally:
            flush_measured_hashes()

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Refusing optimized Python: cache qualification uses assertions')
    sys.exit(main())
