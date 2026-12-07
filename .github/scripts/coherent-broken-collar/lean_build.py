#!/usr/bin/env python3
"""Private-output Lean closure builder; never mutates shared source roots."""
import argparse, base64, concurrent.futures, fcntl, hashlib, json, math, os, pathlib, re, subprocess, sys, time

# CI-only port: preserve local logical paths, but never execute on the shared host.
if (os.environ.get('GITHUB_ACTIONS') != 'true' or
        os.environ.get('RUNNER_ENVIRONMENT') != 'github-hosted' or
        os.environ.get('RUNNER_OS') != 'Linux' or
        os.environ.get('GITHUB_REPOSITORY') != 'gexahedron/unit-vector-flows-lean' or
        os.environ.get('GITHUB_EVENT_NAME') != 'pull_request' or
        os.environ.get('GITHUB_HEAD_REF') != 'codex/coherent-broken-collar-verification-20261206-6f8b' or
        os.environ.get('GITHUB_BASE_REF') != 'main'):
    raise RuntimeError('Only the dedicated isolated GitHub-hosted CI job may run this port')

BASE = pathlib.Path('/workspace/scratch/33b22a72589c')
REPO = BASE / 'unit-vector-flows-lean'
SHARED = pathlib.Path('/workspace/scratch/5fb2342231f8/unit-vector-flows-lean')
BOUNDARY_BASE = pathlib.Path('/workspace/scratch/cbf0fcea624f')
RIGID_BASE = pathlib.Path('/workspace/scratch/e351f6a4b9b5')
TOOLCHAIN = pathlib.Path('/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux')
LEAN = TOOLCHAIN / 'bin/lean'
PACKAGES = [p['name'] for p in json.loads((REPO/'lake-manifest.json').read_text())['packages']]
ROOTS = [REPO] + [REPO/'.lake/packages'/p for p in PACKAGES]
BUILDROOTS = [p/'.lake/build/lib/lean' for p in ROOTS]
SHARED_BUILDS = []  # CI owns verified external artifacts; no peer paths are read.
BUILTIN = TOOLCHAIN/'lib/lean'
LOGS = BASE/'build/logs'
RECEIPTS = BASE/'build/receipts'
REUSED = BASE/'build/reused'
for p in BUILDROOTS + [LOGS, RECEIPTS, REUSED]: p.mkdir(parents=True, exist_ok=True)
PRIVATE_OUTPUT_ROOTS=tuple(set([BASE.resolve()]+BUILDROOTS+[p.resolve() for p in BUILDROOTS]))
ENV = os.environ.copy()
ENV['PATH'] = str(TOOLCHAIN/'bin') + os.pathsep + ENV['PATH']
ENV['LEAN_PATH'] = os.pathsep.join(str(p) for p in BUILDROOTS+SHARED_BUILDS)
ENV['LEAN_SRC_PATH'] = os.pathsep.join(str(p) for p in ROOTS)
ENV['MATHLIB_CACHE_DIR'] = str(BASE/'build/mathlib-cache')
CONFIGS = [REPO/p for p in ['lean-toolchain','lake-manifest.json','lakefile.toml']]
SOURCE_REPLAY_POLICY = BASE/'build/transitive-source-replay-policy.json'
SOURCE_REPLAY_SCHEMA = 'recursive-source-dag-sha256-v1'
_SOURCE_REPLAY_NODES = {}
_SOURCE_REPLAY_AFFECTED = set()
OWNED_STRICT_MODULES=set(json.loads((BASE/'build/expected-sources.json').read_text())['targets'])
# Preserve the producer's exact ten public-root resource recipes after those roots become inherited.
INHERITED_PR31_STRICT_MODULES=frozenset(['JainFirst.Analysis.NativeCurveLocalFullness', 'JainFirst.Native.StripChartIndexTwoRealCoordinate', 'JainFirst.Pairwise.NativeCoherentGluingLocalFullnessTrine', 'JainFirst.Pairwise.NativeCoherentGluingLocalFullnessStage', 'JainFirst.Native.StripChartKernelBoundRealCoordinate', 'JainFirst.Pairwise.NativeBaseStageLocalFullnessKernel', 'JainFirst.Pairwise.NativeBaseStageLocalFullnessProduct', 'JainFirst.Pairwise.NativeCoherentGluingLocalFullnessBase', 'JainFirst.Pairwise.NativeCoherentGluingLocalFullnessAllStages', 'JainFirst.Pairwise.NativeCoherentGluingLocalFullnessAudit'])
# Fixed stronger recipes from the independently qualified ordinary37 producer.
# No profile is inferred from arbitrary restored receipt contents.
INHERITED_PR37_STRICT_MODULES=frozenset([
    'JainFirst.Floer.StripFiniteWindowSeparation',
    'JainFirst.Pairwise.NativeOrdinaryPhasePositionPoint',
    'JainFirst.Pairwise.NativeOrdinaryPhasePositionKernel',
    'JainFirst.Pairwise.NativeOrdinaryPhasePosition',
    'JainFirst.Pairwise.NativeOrdinaryPhasePositionConvergence',
    'JainFirst.Pairwise.NativeOrdinaryTranslationAlignment',
    'JainFirst.Pairwise.NativeOrdinaryCoherentPhaseEquations',
    'JainFirst.Pairwise.NativeOrdinaryCoherentInjectivity',
    'JainFirst.Pairwise.NativeOrdinaryCoherentInjectivityFamily'])
INHERITED_PR37_REGISTRY_PATH=BASE/'build/inherited-ordinary37.json'
INHERITED_PR37_REGISTRY_SHA='92bcf5bbbf4e1bff7de6162da00f31cb364507fa1d15fca2d47273f0a53268f9'
def require_registry(ok,msg):
    if not ok:raise RuntimeError(msg)
require_registry(hashlib.sha256(INHERITED_PR37_REGISTRY_PATH.read_bytes()).hexdigest()==INHERITED_PR37_REGISTRY_SHA,
                 'The reviewed inherited37 registry bytes differ')
INHERITED_PR37_REGISTRY=json.loads(INHERITED_PR37_REGISTRY_PATH.read_text())
require_registry(json.loads((BASE/'build/expected-sources.json').read_text())['inherited_ordinary37_registry_sha256']==INHERITED_PR37_REGISTRY_SHA,
                 'The caller specification and reviewed registry hash differ')
require_registry(set(INHERITED_PR37_REGISTRY['modules'])==set(INHERITED_PR37_STRICT_MODULES),
                 'The fixed inherited37 module inventory differs')
require_registry(INHERITED_PR37_REGISTRY['producer']=={
    'source_commit':'653507215f907fd3bca795e79e83d4c6719d45c5',
    'helper_commit':'ef7f7cd697601be0dc69541ea4a6e9b239d5f9e6',
    'run_id':47831765399,'run_attempt':1,'job_id':146672209824,
    'workflow_commit':'db45eef9e4b543beb605d7b8b5eefef52127bf04',
    'artifact_id':16065798754,
    'artifact_zip_sha256':'beed4e8475250cd94d20dbe3fe106dd2b947abb90a978e8f38e5762658327631',
    'independent_full_qualification_sha256':'cfac128cd08de9a641b4869b2d3757483c0b2ccc82c7d5f81a773397a8fb91e8',
    'independent_final_acceptance_sha256':'d985b7b7216f5ab0c45081da056a6f01278025a360b0ea69320833a48657736c'},
    'The inherited37 producer/qualification identity differs')

MEMORY_RETRY_SCHEMA='gexahedron.lean-memory-retry/v1'
MEMORY_RETRY_MIB=10000
MEMORY_RETRY_AVAILABLE_MIB=12048
MEMORY_FAILURE_LOG=(b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: "
                    b"excessive memory consumption detected at 'interpreter' "
                    b"(potential solution: increase memory consumption threshold)")
MAX_RETRY_RECEIPT_BYTES=4*1024*1024
MAX_RETRY_LOG_BYTES=4096

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
COMPILER_SHA=sha(LEAN)
# The exact owned strict targets share an isolated 10000 MiB initial budget.
# Existing inherited isolation and per-module caps remain unchanged.
# Each receipt records the memory cap used by its exact compiler command.
ISOLATED_MODULES=OWNED_STRICT_MODULES | INHERITED_PR31_STRICT_MODULES | INHERITED_PR37_STRICT_MODULES | {'JainFirst.DiscRotatingFredholm',
                  'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision',
                  'JainFirst.Floer.Cards.TorusAlgebraBaseChange',
                  'JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives',
                  'JainFirst.Floer.V4.PairExistence.StationaryStripTrace'}

def module_memory_mib(module):
    if module in OWNED_STRICT_MODULES | INHERITED_PR31_STRICT_MODULES | INHERITED_PR37_STRICT_MODULES:return 10000
    if module in {'JainFirst.Floer.BoundaryScaleLowerPatchClassExcision',
                  'JainFirst.Floer.Cards.TorusAlgebraBaseChange',
                  'JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives',
                  'JainFirst.Floer.V4.PairExistence.StationaryStripTrace'}:return 10000
    return 6144 if module=='JainFirst.DiscRotatingFredholm' else 4096

def package_options(module,node):
    """The options declared by the exact pinned library's Lake configuration."""
    if node['root'].name=='mathlib' and module.split('.')[0] in {'Mathlib','Archive','Counterexamples'}:
        return ['-Dpp.unicode.fun=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3',
                '-Dweak.linter.unreachableTactic=false','-Dweak.linter.unnecessarySeqFocus=false',
                '-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.style.header=true',
                '-Dweak.linter.checkInitImports=true','-Dweak.linter.allScriptsDocumented=true',
                '-Dweak.linter.style.longFile=1500']
    if node['root'].name=='TauCeti' and module.split('.')[0]=='TauCeti':
        return ['-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.unusedVariables.analyzeTactics=true',
                '-Dweak.linter.style.longFile=1500','-Dweak.linter.style.longFileDefValue=1500',
                '-Dweak.linter.style.header=true','-DwarningAsError=true']
    return []

def package_configuration(node):
    if node['root']==REPO:return {}
    return {str(p):sha(p) for name in ['lakefile.lean','lakefile.toml','lean-toolchain','lake-manifest.json']
            if (p:=node['root']/name).exists()}

def retry_require(ok,message):
    if not ok:raise ValueError(message)

def retry_json(raw):
    def unique(pairs):
        value={}
        for key,item in pairs:
            retry_require(key not in value,'Duplicate retry receipt JSON key')
            value[key]=item
        return value
    def invalid(value):raise ValueError('Non-finite retry receipt JSON')
    return json.loads(raw,object_pairs_hook=unique,parse_constant=invalid)

def compiler_command(module,node,strict,memory):
    command=[str(LEAN),'-j1','-M'+str(memory)]+package_options(module,node)
    if strict:command+=['-DwarningAsError=true']
    return command+['-o',str(node['output']),'-i',str(node['output'].with_suffix('.ilean')),str(node['source'])]

def execution_environment_sha256():
    # Bind equality of the two environments without exporting environment values.
    return hashlib.sha256(json.dumps(ENV,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def retry_ci_times(q):
    ci=q['ciExecution']
    retry_require(all(isinstance(ci.get(k),str) and re.fullmatch(r'[1-9][0-9]*',ci[k])
                      for k in ('GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT')),'Missing retry producer identity')
    retry_require(all(isinstance(ci.get(k),str) and re.fullmatch(r'[0-9a-f]{40}',ci[k])
                      for k in ('GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA')),'Invalid retry workflow identity')
    retry_require(ci['GITHUB_SHA']==ci['CONSERVATION_CI_WORKFLOW_SHA'],'Retry workflow identity differs')
    start,finish=ci['started_unix_time'],ci['finished_unix_time']
    retry_require(all(type(t) in (int,float) and math.isfinite(t) for t in (start,finish))
                  and 0<start<=finish,'Invalid retry invocation times')
    return start,finish

def validate_memory_failure(module,node,q,log):
    """Only a direct, stable inherited baseline memory exception is eligible."""
    baseline=module_memory_mib(module)
    retry_require(node['root']==REPO and module not in OWNED_STRICT_MODULES
                  and baseline in (4096,6144),'Module is not eligible for a memory retry')
    retry_require(q['module']==module and 'memoryRetry' not in q and 'verificationKind' not in q,
                  'Indirect, nested, or wrong-module memory failure')
    retry_require(type(q['exit_code']) is int and q['exit_code']!=0 and q['stable'] is True,
                  'Not a stable failed compiler invocation')
    retry_require(type(log) is bytes and len(log)<=MAX_RETRY_LOG_BYTES and log.strip()==MEMORY_FAILURE_LOG
                  and hashlib.sha256(log).hexdigest()==q['log_sha256'],'Not the exact observed memory diagnostic')
    retry_require(q['compilerDistribution']=={'release':'v4.36.0','lean_binary_sha256':COMPILER_SHA}
                  and q['cwd']==str(REPO) and q['warningAsError'] is False
                  and q['command']==compiler_command(module,node,False,baseline),
                  'Failed invocation does not have the exact baseline recipe')
    retry_require(q['packageOptions']==package_options(module,node)
                  and q['packageConfiguration']==package_configuration(node)
                  and q['source_and_imports_before']==q['source_and_imports_after'],
                  'Failed invocation input/configuration snapshots differ')
    retry_require(isinstance(q.get('environment_sha256'),str)
                  and re.fullmatch(r'[0-9a-f]{64}',q['environment_sha256']),'Missing failed environment fingerprint')
    start,finish=retry_ci_times(q)
    if 'sourceReplay' in q:
        replay=q['sourceReplay']
        retry_require(replay['kind']=='fresh-compiler' and replay['strictInvocation'] is False
                      and replay['before']==replay['after'] and replay['started_unix_time']==start
                      and type(replay['finished_unix_time']) in (int,float)
                      and math.isfinite(replay['finished_unix_time']) and finish<=replay['finished_unix_time'],
                      'Failed recursive replay certificate is unstable')
    return baseline

def retry_embedded_failure(module,node,envelope):
    retry_require(envelope['schema']==MEMORY_RETRY_SCHEMA and type(envelope['retry_number']) is int
                  and envelope['retry_number']==1 and type(envelope['retry_memory_mib']) is int
                  and envelope['retry_memory_mib']==MEMORY_RETRY_MIB,
                  'Unsupported memory retry envelope')
    raw64,log64=envelope['failed_receipt_b64'],envelope['failed_log_b64']
    retry_require(isinstance(raw64,str) and len(raw64)<=4*((MAX_RETRY_RECEIPT_BYTES+2)//3)
                  and isinstance(log64,str) and len(log64)<=4*((MAX_RETRY_LOG_BYTES+2)//3),
                  'Embedded memory failure exceeds byte bound')
    raw,log=base64.b64decode(raw64,validate=True),base64.b64decode(log64,validate=True)
    retry_require(len(raw)<=MAX_RETRY_RECEIPT_BYTES and len(log)<=MAX_RETRY_LOG_BYTES
                  and hashlib.sha256(raw).hexdigest()==envelope['failed_receipt_sha256']
                  and hashlib.sha256(log).hexdigest()==envelope['failed_log_sha256'],
                  'Embedded memory failure hash differs')
    first=retry_json(raw)
    baseline=validate_memory_failure(module,node,first,log)
    retry_require(type(envelope['baseline_memory_mib']) is int and envelope['baseline_memory_mib']==baseline
                  and envelope['failed_ci']==first['ciExecution'],
                  'Memory retry baseline identity differs')
    stem=module+'.'+envelope['failed_receipt_sha256']
    retry_require(envelope['history']=={
        'receipt':{'path':str(RECEIPTS/'history'/(stem+'.json')),'sha256':envelope['failed_receipt_sha256']},
        'log':{'path':str(RECEIPTS/'history'/(stem+'.log')),'sha256':envelope['failed_log_sha256']}},
        'Memory failure history identity differs')
    return first,raw,log

def receipt_memory_mib(module,node,q):
    """Normal budgets stay fixed; only a fully verified envelope admits 10000."""
    if 'memoryRetry' not in q:return module_memory_mib(module)
    envelope=q['memoryRetry']
    first,_,_=retry_embedded_failure(module,node,envelope)
    retry_require(q['module']==module and 'verificationKind' not in q and q['stable'] is True
                  and q['command']==compiler_command(module,node,False,MEMORY_RETRY_MIB),
                  'Retry does not use the exact second invocation recipe')
    retry_require(first['command'][:2]+['-M10000']+first['command'][3:]==q['command'],
                  'Retry changed a command field other than memory')
    for key in ('cwd','warningAsError','packageOptions','packageConfiguration','compilerDistribution','environment_sha256'):
        retry_require(q[key]==first[key],'Retry changed '+key)
    retry_require(q['source_and_imports_before']==q['source_and_imports_after']==first['source_and_imports_after'],
                  'Inputs changed between memory attempts')
    start,finish=retry_ci_times(q)
    _,first_finish=retry_ci_times(first)
    retry_require(envelope['retry_ci']==q['ciExecution'] and all(q['ciExecution'][k]==first['ciExecution'][k]
        for k in ('GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA')),
        'Memory attempts have different producer identities')
    admission=envelope['admission']
    retry_require(type(admission['other_workers']) is int and admission['other_workers']==0
                  and type(admission['available_memory_mib']) is int
                  and admission['available_memory_mib']>=MEMORY_RETRY_AVAILABLE_MIB
                  and type(admission['unix_time']) in (int,float) and math.isfinite(admission['unix_time'])
                  and first_finish<=admission['unix_time']<=start,'Invalid isolated retry admission')
    retry_require(('sourceReplay' in first)==('sourceReplay' in q),'Retry lost or invented a recursive certificate')
    if 'sourceReplay' in q:
        before,after=first['sourceReplay'],q['sourceReplay']
        retry_require(all(before[k]==after[k] for k in ('kind','strictInvocation','before','after'))
                      and before['finished_unix_time']<=admission['unix_time']
                      and after['started_unix_time']==start and type(after['finished_unix_time']) in (int,float)
                      and math.isfinite(after['finished_unix_time']) and finish<=after['finished_unix_time'],
                      'Recursive source evidence changed between memory attempts')
    return MEMORY_RETRY_MIB

def memory_retry_request(module,node,strict,queue_started):
    retry_require(not strict,'Owned strict targets are never automatically retried')
    receipt=RECEIPTS/(module+'.json');log_path=LOGS/(module+'.log')
    retry_require(receipt.is_file() and not receipt.is_symlink() and log_path.is_file()
                  and not log_path.is_symlink(),'Missing direct failed receipt/log')
    retry_require(receipt.stat().st_size<=MAX_RETRY_RECEIPT_BYTES and log_path.stat().st_size<=MAX_RETRY_LOG_BYTES,
                  'Failed invocation evidence exceeds byte bound')
    raw,log=receipt.read_bytes(),log_path.read_bytes();first=retry_json(raw)
    baseline=validate_memory_failure(module,node,first,log)
    retry_require(first['ciExecution']['started_unix_time']>=queue_started and all(
        first['ciExecution'][k]==os.environ.get(k) for k in
        ('GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA')),
        'Failed baseline is not from this queue/run')
    retry_require(first['source_and_imports_after']==snapshot(node)
                  and first['environment_sha256']==execution_environment_sha256()
                  and sha(LEAN)==COMPILER_SHA,'Inputs/compiler/environment changed after baseline failure')
    if source_replay_required(module):
        retry_require(first['sourceReplay']['after']==transitive_source_certificate(module),
                      'Recursive source inputs changed after baseline failure')
    raw_sha=hashlib.sha256(raw).hexdigest();log_sha=hashlib.sha256(log).hexdigest()
    stem=module+'.'+raw_sha;history=RECEIPTS/'history';history.mkdir(exist_ok=True)
    for path,data,digest in ((history/(stem+'.json'),raw,raw_sha),(history/(stem+'.log'),log,log_sha)):
        if path.exists():retry_require(path.is_file() and not path.is_symlink() and sha(path)==digest,'Existing retry history differs')
        else:
            with path.open('xb') as stream:stream.write(data)
        retry_require(sha(path)==digest,'Memory failure history copy differs')
    retry_require(receipt.read_bytes()==raw and log_path.read_bytes()==log,'Memory failure changed while preserving evidence')
    return {'schema':MEMORY_RETRY_SCHEMA,'retry_number':1,'baseline_memory_mib':baseline,
        'retry_memory_mib':MEMORY_RETRY_MIB,'failed_receipt_sha256':raw_sha,'failed_log_sha256':log_sha,
        'failed_receipt_b64':base64.b64encode(raw).decode('ascii'),'failed_log_b64':base64.b64encode(log).decode('ascii'),
        'failed_ci':first['ciExecution'],'history':{
            'receipt':{'path':str(history/(stem+'.json')),'sha256':raw_sha},
            'log':{'path':str(history/(stem+'.log')),'sha256':log_sha}}}

def admit_memory_retry(module,node,request,other_workers):
    first,raw,log=retry_embedded_failure(module,node,request)
    retry_require(type(other_workers) is int and other_workers==0,'Memory retry must drain every other worker')
    retry_require((RECEIPTS/(module+'.json')).read_bytes()==raw and (LOGS/(module+'.log')).read_bytes()==log,
                  'Pending baseline evidence changed')
    for entry in request['history'].values():
        retry_require(sha(pathlib.Path(entry['path']))==entry['sha256'],'Pending history evidence changed')
    retry_require(first['source_and_imports_after']==snapshot(node)
                  and first['environment_sha256']==execution_environment_sha256() and sha(LEAN)==COMPILER_SHA,
                  'Inputs/compiler/environment changed while draining workers')
    if source_replay_required(module):
        retry_require(first['sourceReplay']['after']==transitive_source_certificate(module),
                      'Recursive source inputs changed while draining workers')
    available=memory_available_mib()
    retry_require(type(available) is int and available>=MEMORY_RETRY_AVAILABLE_MIB,
                  'Isolated retry needs at least 12048 MiB available')
    return {**request,'admission':{'other_workers':0,'available_memory_mib':available,'unix_time':time.time()}}

def archive_receipt(module):
    old=RECEIPTS/(module+'.json')
    if not old.exists():return
    history=RECEIPTS/'history';history.mkdir(exist_ok=True)
    stem=module+'.'+sha(old)
    (history/(stem+'.json')).write_bytes(old.read_bytes())
    log=LOGS/(module+'.log')
    if log.exists():(history/(stem+'.log')).write_bytes(log.read_bytes())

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
        if src.exists():return src,(out/rel).with_suffix('.olean'),root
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

def configure_source_replay(nodes):
    """Mark every descendant of a changed-source seed, regardless of artifact bytes.

    These modules require a genuine local compiler invocation carrying a current
    recursive source certificate. The policy is durable across scheduler restarts;
    a successful direct-input-only receipt can never discharge this requirement.
    """
    global _SOURCE_REPLAY_NODES, _SOURCE_REPLAY_AFFECTED
    policy=json.loads(SOURCE_REPLAY_POLICY.read_text())
    if policy.get('schema')!='forced-transitive-source-replay-v1':
        raise ValueError('Unrecognized transitive source replay policy')
    seeds=set(policy['seeds']);memo={};visiting=set()
    def affected(m):
        if m not in nodes:return False
        if m in memo:return memo[m]
        if m in visiting:raise ValueError('Source import cycle: '+m)
        visiting.add(m)
        result=m in seeds or any(affected(d) for d in nodes[m]['imports'])
        visiting.remove(m);memo[m]=result
        return result
    _SOURCE_REPLAY_NODES=dict(nodes)
    _SOURCE_REPLAY_AFFECTED={m for m in nodes if affected(m)}
    return set(_SOURCE_REPLAY_AFFECTED)

def source_replay_required(module):
    if module not in _SOURCE_REPLAY_NODES:
        merged=dict(_SOURCE_REPLAY_NODES);merged.update(closure([module]))
        configure_source_replay(merged)
    return module in _SOURCE_REPLAY_AFFECTED

def transitive_source_certificate(module):
    """Hash the present complete source DAG, configurations and compiler.

    Digests are per module: changing Core cannot change the digest of its Frames
    ancestors. Each invocation rereads sources/configuration; no fingerprint is
    cached across a compiler run or across receipt validation calls.
    """
    source_replay_required(module)
    memo={};visiting=set();package_configs={}
    configs={str(p):sha(p) for p in CONFIGS}
    compiler=sha(LEAN)
    if compiler!=COMPILER_SHA:raise ValueError('Compiler changed during replay')
    def digest(m):
        if m in memo:return memo[m]
        if m not in _SOURCE_REPLAY_NODES:
            if locate(m)[0] is not None:raise ValueError('Source graph is incomplete: '+m)
            payload={'builtin':m,'compiler':compiler}
        else:
            if m in visiting:raise ValueError('Source import cycle: '+m)
            visiting.add(m);node=_SOURCE_REPLAY_NODES[m]
            if imports(node['source'])!=node['imports']:
                raise ValueError('Source import header changed during replay: '+m)
            root=str(node['root'])
            if root not in package_configs:package_configs[root]=package_configuration(node)
            payload={'module':m,'source':str(node['source']),
                     'source_sha256':sha(node['source']),
                     'configuration':configs,'packageConfiguration':package_configs[root],
                     'packageOptions':package_options(m,node),'compiler':compiler,
                     'imports':[[d,digest(d)] for d in node['imports']]}
            visiting.remove(m)
        memo[m]=hashlib.sha256(json.dumps(payload,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        return memo[m]
    value=digest(module)
    return {'schema':SOURCE_REPLAY_SCHEMA,'module':module,'sha256':value,
            'source_modules':sum(m in _SOURCE_REPLAY_NODES for m in memo)}

def source_replay_receipt_current(module,node,receipt):
    """Validate a fresh invocation certificate, without accepting peer reuse."""
    if not source_replay_required(module):return True
    try:
        if receipt.get('verificationKind'):return False
        replay=receipt['sourceReplay']
        if replay.get('kind')!='fresh-compiler':return False
        if not isinstance(replay.get('strictInvocation'),bool):return False
        if replay['before']!=replay['after']:return False
        if replay['after']!=transitive_source_certificate(module):return False
        if not (isinstance(replay.get('started_unix_time'),(int,float)) and
                isinstance(replay.get('finished_unix_time'),(int,float)) and
                replay['started_unix_time']<=replay['finished_unix_time']):return False
        declared=package_options(module,node)
        expected=[str(LEAN),'-j1','-M'+str(receipt_memory_mib(module,node,receipt))]+declared
        if replay['strictInvocation']:expected+=['-DwarningAsError=true']
        expected+=['-o',str(node['output']),'-i',str(node['output'].with_suffix('.ilean')),str(node['source'])]
        if receipt.get('command')!=expected:return False
        if receipt.get('warningAsError')!=(replay['strictInvocation'] or '-DwarningAsError=true' in declared):return False
        actualroot=node['source'].resolve()
        for _ in module.split('.'):actualroot=actualroot.parent
        return receipt.get('cwd')==str(actualroot)
    except (OSError,ValueError,KeyError,TypeError):return False

def validate_source_replay_closure(nodes,strict_roots=()):
    """Collector gate: validate every affected module, including inherited ones."""
    affected=configure_source_replay(nodes);strict=set(strict_roots);visited=set();rows=[]
    def visit(m):
        if m not in affected or m in visited:return
        for d in nodes[m]['imports']:visit(d)
        if not local_receipt_current(m,nodes[m],m in strict):
            raise ValueError('Current transitive source replay is missing: '+m)
        receipt=RECEIPTS/(m+'.json');data=json.loads(receipt.read_text())
        rows.append({'module':m,'receipt':str(receipt),'receipt_sha256':sha(receipt),
                     'certificate':data['sourceReplay']['after']})
        visited.add(m)
    for m in sorted(affected):visit(m)
    return {'schema':SOURCE_REPLAY_SCHEMA,'policy_sha256':sha(SOURCE_REPLAY_POLICY),
            'affected_count':len(affected),'validated':rows}

def outputs(out):
    return [out, pathlib.Path(str(out)+'.private'),pathlib.Path(str(out)+'.server'),out.with_suffix('.ir'),out.with_suffix('.ilean'),out.with_suffix('.ir.sig')]

def points_into_private_outputs(path):
    """Reject reverse producer links before replacing any private candidate."""
    try:resolved=path.resolve(strict=True)
    except (OSError,RuntimeError):return True
    return any(resolved==root or root in resolved.parents for root in PRIVATE_OUTPUT_ROOTS)

def effective_output(module,out):
    if out.exists():return out
    if module.startswith(('JainFirst','TauCeti')):return out
    rel=pathlib.Path(*module.split('.')).with_suffix('.olean')
    for shared in SHARED_BUILDS:
        candidate=shared/rel
        if all(p.exists() for p in outputs(candidate)):return candidate
    return out

def link_shared_external():
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return 0


def snapshot(node):
    paths=[node['source']]+CONFIGS
    for m in node['imports']:
        src,out,_=locate(m)
        if src is not None:
            out=effective_output(m,out)
            paths += [src] + [p for p in outputs(out) if p.exists()]
    return {str(p):sha(p) for p in paths}

_CI_EXTERNAL_INVENTORY = None

def pinned_external(module,node):
    """Accept only this run's exact pinned public-cache bootstrap inventory."""
    global _CI_EXTERNAL_INVENTORY
    if source_replay_required(module) or node['root']==REPO:return False
    try:
        if _CI_EXTERNAL_INVENTORY is None:
            provenance=json.loads((BASE/'build/ci-bootstrap/provenance.json').read_text())
            path=BASE/'build/ci-bootstrap/external-artifacts.json'
            if provenance.get('status')!='ready' or sha(path)!=provenance['external_artifact_inventory_sha256']:return False
            _CI_EXTERNAL_INVENTORY=json.loads(path.read_text())
        row=_CI_EXTERNAL_INVENTORY[module]
        if sha(node['source'])!=row['source_sha256']:return False
        return all(p.is_file() and not p.is_symlink() and
                   row['artifacts'][suffix]['path']==str(p) and
                   row['artifacts'][suffix]['sha256']==sha(p)
                   for suffix,p in zip(('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig'),outputs(node['output'])))
    except (OSError,ValueError,KeyError):return False


def inherited_pr37_receipt_current(module,node,q,receipt_path):
    """The stronger dependency recipe is fixed by one qualified producer."""
    if module not in INHERITED_PR37_STRICT_MODULES:return True
    pin=INHERITED_PR37_REGISTRY['modules'][module]
    if sha(receipt_path)!=pin['receipt_sha256']:return False
    if q.get('module')!=module or q.get('exit_code')!=0 or q.get('stable') is not True:return False
    if q.get('warningAsError') is not True or 'memoryRetry' in q or 'verificationKind' in q:return False
    if q.get('command')!=pin['command'] or q.get('command')!=compiler_command(module,node,True,10000):return False
    if q.get('cwd')!=pin['cwd'] or q.get('packageOptions')!=pin['packageOptions'] or q.get('packageConfiguration')!=pin['packageConfiguration']:return False
    if q.get('compilerDistribution')!=pin['compilerDistribution']:return False
    if q.get('source_and_imports_before')!=q.get('source_and_imports_after'):return False
    current=q['source_and_imports_after']
    if current.get(str(node['source']))!=pin['source_sha256']:return False
    if hashlib.sha256(json.dumps(current,sort_keys=True,separators=(',',':')).encode()).hexdigest()!=pin['source_inputs_sha256']:return False
    if q.get('artifacts')!=pin['artifacts'] or q.get('all_six_artifacts') is not True:return False
    if q.get('log_sha256')!=pin['log_sha256'] or q.get('ciExecution')!=pin['ciExecution']:return False
    ci=q['ciExecution']
    if ci.get('GITHUB_RUN_ID')!='47831765399' or ci.get('GITHUB_RUN_ATTEMPT')!='1':return False
    if ci.get('GITHUB_SHA')!='db45eef9e4b543beb605d7b8b5eefef52127bf04' or ci.get('CONSERVATION_CI_WORKFLOW_SHA')!='db45eef9e4b543beb605d7b8b5eefef52127bf04':return False
    # The unchanged caller immediately checks actual current inputs, complete
    # recursive source certificates, log bytes and every physical output part.
    return True

def local_receipt_current(module,node,strict):
    """Require exact inputs AND outputs. Call only once all dependencies are valid."""
    p=RECEIPTS/(module+'.json')
    if not p.exists():return False
    try:
        q=json.loads(p.read_text())
        if not inherited_pr37_receipt_current(module,node,q,p):return False
        if q.get('exit_code')!=0 or not q.get('stable'):return False
        if strict and not q.get('warningAsError'):return False
        if not source_replay_receipt_current(module,node,q):return False
        if q.get('source_and_imports_before')!=q.get('source_and_imports_after'):return False
        if q.get('source_and_imports_after')!=snapshot(node):return False
        artifacts=outputs(node['output'])
        if not all(p.exists() for p in artifacts):return False
        if q.get('artifacts')!={str(p):sha(p) for p in artifacts}:return False
        if q.get('compilerDistribution',{}).get('lean_binary_sha256',COMPILER_SHA)!=COMPILER_SHA:return False
        if 'compilerDistribution' not in q and q.get('command',[None])[0]!=str(LEAN):return False
        if node['root']==REPO:
            # Same-source cache generations still require the exact current
            # compiler recipe; a valid hash inventory alone is insufficient.
            if not isinstance(q.get('warningAsError'),bool):return False
            expected=[str(LEAN),'-j1','-M'+str(receipt_memory_mib(module,node,q))]+package_options(module,node)
            if q['warningAsError']:expected+=['-DwarningAsError=true']
            expected+=['-o',str(node['output']),'-i',str(node['output'].with_suffix('.ilean')),str(node['source'])]
            if q.get('command')!=expected or q.get('cwd')!=str(REPO):return False
        if node['root']!=REPO:
            if q.get('packageOptions')!=package_options(module,node):return False
            if q.get('packageConfiguration')!=package_configuration(node):return False
        if q.get('verificationKind')=='exact-input-shared-project-reuse':
            producer=pathlib.Path(q['producerCopy'])
            if sha(producer)!=q['producerReceiptSHA256']:return False
            log=REUSED/(module+'.producer.log')
            if sha(log)!=q['producerLogSHA256']:return False
        elif sha(LOGS/(module+'.log'))!=q.get('log_sha256'):return False
        return True
    except (OSError,ValueError,KeyError,TypeError):return False

def try_shared_project(module,node):
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return False


def shared_active(module):
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return False


def try_boundary_project(module,node):
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return False


def memory_available_mib():
    for line in pathlib.Path('/proc/meminfo').read_text().splitlines():
        if line.startswith('MemAvailable:'):return int(line.split()[1])//1024
    return 0

def canonical_direct_inputs(module,node,local):
    """Exact canonical names used by the rigid-count producer's fresh receipts."""
    expected={'source:'+module:local[str(node['source'])]}
    expected.update({'config:'+p.name:local[str(p)] for p in CONFIGS})
    suffixes=['.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig']
    for dependency in node['imports']:
        src,out,_=locate(dependency)
        if src is None:continue
        expected['source:'+dependency]=local[str(src)]
        for suffix,p in zip(suffixes,outputs(effective_output(dependency,out))):
            expected['artifact:'+dependency+suffix]=local[str(p)]
    return expected

def try_rigid_project(module,node):
    """Disabled: the isolated conservation CI job never consults other lanes."""
    return False


def build_one(module,node,strict,memory_retry=None):
    src,out,root=node['source'],node['output'],node['root']
    out.parent.mkdir(parents=True,exist_ok=True)
    source_replay=source_replay_required(module)
    # A focused check may bypass run(); it must not compile against an affected
    # dependency whose own current source replay has not actually completed.
    if source_replay:
        for dependency in node['imports']:
            if dependency not in _SOURCE_REPLAY_AFFECTED:continue
            owned=dependency in OWNED_STRICT_MODULES
            if not local_receipt_current(dependency,_SOURCE_REPLAY_NODES[dependency],owned):
                return False,'Current source replay of dependency is required first: '+dependency
    if memory_retry is not None:
        retry_require(not strict,'Owned strict targets cannot receive a memory retry')
        # A second admission observation immediately precedes the invocation.
        # The scheduler holds its sole retry worker reservation throughout.
        memory_retry=admit_memory_retry(module,node,memory_retry,0)
    if memory_retry is None and local_receipt_current(module,node,strict):return True,''
    if not strict and try_shared_project(module,node):return True,''
    if not strict and try_boundary_project(module,node):return True,''
    if not strict and try_rigid_project(module,node):return True,''
    # External artifacts can arrive from the pinned public cache while we wait.
    if not strict and pinned_external(module,node):
        return True,''
    # Never compile through an artifact symlink into another checkout.
    for p in outputs(out):
        if p.exists() or p.is_symlink():p.unlink()
    replay_before=transitive_source_certificate(module) if source_replay else None
    before=snapshot(node)
    memory=module_memory_mib(module) if memory_retry is None else MEMORY_RETRY_MIB
    declared_options=package_options(module,node)
    declared_configuration=package_configuration(node)
    command=compiler_command(module,node,strict,memory)
    environment_sha256=execution_environment_sha256()
    start=time.monotonic();started_unix=time.time()
    actualroot=src.resolve()
    for _ in module.split('.'): actualroot=actualroot.parent
    result=subprocess.run(command,cwd=actualroot,env=ENV,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    archive_receipt(module)
    (LOGS/(module+'.log')).write_bytes(result.stdout)
    after=snapshot(node)
    replay_after=transitive_source_certificate(module) if source_replay else None
    receipt={'module':module,'command':command,'cwd':str(actualroot),'source_and_imports_before':before,'source_and_imports_after':after,'stable':before==after and declared_configuration==package_configuration(node) and environment_sha256==execution_environment_sha256(),'exit_code':result.returncode,'seconds':round(time.monotonic()-start,3),'warningAsError':strict or '-DwarningAsError=true' in declared_options,'packageOptions':declared_options,'packageConfiguration':declared_configuration,'environment_sha256':environment_sha256,'artifacts':{str(p):sha(p) for p in outputs(out) if p.exists()},'all_six_artifacts':all(p.exists() for p in outputs(out)),'log_sha256':hashlib.sha256(result.stdout).hexdigest(),'compilerDistribution':{'release':'v4.36.0','lean_binary_sha256':COMPILER_SHA}}
    receipt['ciExecution']={k:os.environ.get(k) for k in ['GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA']}
    receipt['ciExecution'].update(started_unix_time=started_unix,finished_unix_time=time.time())
    if source_replay:
        receipt['sourceReplay']={'kind':'fresh-compiler','strictInvocation':strict,
                                 'before':replay_before,'after':replay_after,
                                 'started_unix_time':started_unix,'finished_unix_time':time.time()}
        receipt['stable']=receipt['stable'] and replay_before==replay_after
    if memory_retry is not None:
        receipt['memoryRetry']={**memory_retry,'retry_ci':dict(receipt['ciExecution'])}
    (RECEIPTS/(module+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    if result.returncode or not receipt['stable'] or not receipt['all_six_artifacts']:
        return False,result.stdout.decode(errors='replace')[-16000:]
    if memory_retry is not None:receipt_memory_mib(module,node,receipt)
    return True,''

def run(targets,jobs,strict_roots,plan=False):
    initial_memory_available=memory_available_mib()
    normal_slot_ceiling=min(jobs,max(0,(initial_memory_available-2048)//4096))
    if not plan and normal_slot_ceiling==0:
        raise RuntimeError('Need at least 6144 MiB available for one bounded normal compiler')
    nodes=closure(targets)
    configure_source_replay(nodes)
    (BASE/'build/current-closure.json').write_text(json.dumps({m:{k:str(v) if isinstance(v,pathlib.Path) else v for k,v in n.items()} for m,n in nodes.items()},indent=2)+'\n')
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
    retry_pending={};retry_attempted=set();retry_active=set();retry_ledger={}
    queue_started=time.time()
    visited=set()
    def validate_cached(m):
        if m not in nodes:return True
        if m in visited:return m in done
        visited.add(m)
        # Dependencies must be valid first. Changed-source descendants additionally
        # require a fresh recursive source certificate even when output bytes match.
        deps=[validate_cached(d) for d in nodes[m]['imports']]
        if all(deps) and (pinned_external(m,nodes[m]) or local_receipt_current(m,nodes[m],m in strict_roots)):
            done.add(m)
        return m in done
    for m in nodes:validate_cached(m)
    pending-=done
    # This epoch replay may compile only its eight declared owned roots.
    # Missing/incompatible warm dependencies are a hard stop, never a cold build.
    unexpected=sorted(set(pending)-set(strict_roots))
    (BASE/'build/warm-only-plan.json').write_text(json.dumps({
        'schema':'coherent-collar-warm-only-replay/v1','total':len(nodes),
        'reused':len(done),'fresh_owned':sorted(set(pending)&set(strict_roots)),
        'unexpected_non_owned':unexpected},indent=2)+'\n')
    if unexpected:raise RuntimeError('Warm-only collar replay rejects non-owned dependency rebuild: '+', '.join(unexpected))
    def ancestors(m,seen=None):
        if seen is None:seen=set()
        if m not in nodes or m in seen:return seen
        seen.add(m)
        for d in nodes[m]['imports']:ancestors(d,seen)
        return seen
    target_order=sorted(targets,key=lambda t:sum(m in pending and m.startswith('JainFirst.') for m in ancestors(t)))
    rank={}
    for k,target in enumerate(target_order):
        for m in ancestors(target):rank.setdefault(m,k)
    def priority(m):return (rank.get(m,len(targets)),m)
    def job_limit():
        if retry_pending or retry_active:return len(running)
        available=memory_available_mib()
        capacity=max(0,min(jobs,normal_slot_ceiling)-(1 if (BASE/'build/PROBE_RESERVE').exists() else 0))
        if any(m in ISOLATED_MODULES for m in running.values()):capacity=min(capacity,1)
        # Bound each additional normal admission by its full 4096 MiB cap,
        # leaving 2048 MiB for the runner and other processes.
        additional=max(0,(available-2048)//4096)
        return min(capacity,len(running)+additional)
    def checkpoint():
        summary={'targets':targets,'target_priority':target_order,'total':len(nodes),'done':len(done),'pending':len(pending),'running':sorted(running.values()),'pending_by_namespace':dict(__import__('collections').Counter(m.split('.')[0] for m in pending)),'strict_roots_done':sorted(set(strict_roots)&done),'source_replay_required':sorted(_SOURCE_REPLAY_AFFECTED),'source_replay_done':sorted(_SOURCE_REPLAY_AFFECTED&done),'jobs':jobs,'normal_slot_ceiling':normal_slot_ceiling,'initial_memory_available_mib':initial_memory_available,'active_job_limit':job_limit(),'memory_available_mib':memory_available_mib(),'probe_slot_reserved':(BASE/'build/PROBE_RESERVE').exists(),'failed':failed,'unix_time':time.time()}
        summary.update(memory_retry_pending=sorted(retry_pending),memory_retry_attempted=sorted(retry_attempted),
                       memory_retry_active=sorted(retry_active),memory_retries=retry_ledger)
        tmp=BASE/'build/replay-status.json.tmp';tmp.write_text(json.dumps(summary,indent=2)+'\n');tmp.replace(BASE/'build/replay-status.json')
    print(f'Build {len(pending)} modules; reuse {len(done)} cached modules; jobs {jobs}',flush=True)
    print('Target priority: '+', '.join(target_order),flush=True)
    last_cache_check=time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            if time.monotonic()-last_cache_check > 30:
                # Only link files of pending modules; active compilers retain private outputs.
                active=set(running.values())
                cached=[]
                for m in sorted(pending):
                    if m.startswith('JainFirst') or m in active or source_replay_required(m):continue
                    n=nodes[m];rel=pathlib.Path(*m.split('.')).with_suffix('.olean')
                    for shared in SHARED_BUILDS:
                        cand=shared/rel
                        if all(p.exists() for p in outputs(cand)):
                            for src,dst in zip(outputs(cand),outputs(n['output'])):
                                if not dst.exists() and not dst.is_symlink():
                                    dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(src)
                            if pinned_external(m,n) and all(d not in nodes or d in done for d in n['imports']):cached.append(m)
                            break
                done.update(cached);pending.difference_update(cached)
                if cached:print(f'New pinned public-cache hits: {len(cached)}; {len(pending)} pending',flush=True)
                last_cache_check=time.monotonic()
            if (BASE/'build/STOP').exists():
                failed=True;pending.clear()
            if not failed:
                all_ready=sorted((m for m in pending if all(d not in nodes or d in done for d in nodes[m]['imports'])),key=priority)
                ready=[m for m in all_ready if m in strict_roots or not shared_active(m)]
                if retry_pending and not running:
                    m=min(retry_pending,key=priority)
                    try:
                        retry_require(m in ready and m not in retry_attempted,'Retry is not uniquely dependency-ready')
                        request=admit_memory_retry(m,nodes[m],retry_pending[m],len(running))
                        retry_attempted.add(m)
                        retry_active.add(m)
                        retry_pending.pop(m);pending.remove(m)
                        retry_ledger[m].update(status='running',admission=request['admission'])
                        print('MEMORY_RETRY_START '+json.dumps({'module':m,'memory_mib':MEMORY_RETRY_MIB,
                            'admission':request['admission']},sort_keys=True),flush=True)
                        running[pool.submit(build_one,m,nodes[m],m in strict_roots,request)]=m
                    except Exception as error:
                        retry_ledger[m].update(status='admission-failed',error=str(error))
                        print('MEMORY_RETRY_FATAL '+m+': '+str(error),flush=True)
                        failed=True
                # Pending retries drain ordinary workers; active retries retain
                # the sole worker reservation until their actual result returns.
                while not failed and not retry_pending and not retry_active and ready and len(running)<job_limit():
                    # A known heavy module waits for existing workers to drain,
                    # and runs alone. Never interrupt an active compiler.
                    if ready[0] in ISOLATED_MODULES and running:break
                    if ready[0] in ISOLATED_MODULES:
                        required=module_memory_mib(ready[0])+2048
                        if memory_available_mib()<required:
                            print('Insufficient available memory for isolated '+ready[0]+': need '+str(required)+' MiB',flush=True)
                            failed=True;break
                    m=ready.pop(0);pending.remove(m)
                    running[pool.submit(build_one,m,nodes[m],m in strict_roots)]=m
            checkpoint()
            if not running:
                if pending:
                    if not failed and all_ready:time.sleep(.5);continue
                    print('Blocked:',sorted(pending)[:10],flush=True);return 1
                break
            completed,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
            for future in sorted(completed,key=lambda f:priority(running[f])):
                m=running.pop(future)
                was_retry=m in retry_active
                retry_active.discard(m)
                try:ok,msg=future.result()
                except Exception as e:ok,msg=False,repr(e)
                if ok:
                    done.add(m)
                    print(f'[{len(done)}/{len(nodes)}] {m}',flush=True)
                    if was_retry:
                        retry_ledger[m].update(status='succeeded',
                            receipt_sha256=sha(RECEIPTS/(m+'.json')),log_sha256=sha(LOGS/(m+'.log')))
                        print('MEMORY_RETRY_RESULT '+json.dumps({'module':m,'status':'succeeded'},sort_keys=True),flush=True)
                else:
                    print(f'FAILED {m}\n{msg}',flush=True)
                    if was_retry or m in retry_attempted or failed:
                        failed=True
                        if was_retry:
                            retry_ledger[m].update(status='failed',error=msg)
                            print('MEMORY_RETRY_RESULT '+json.dumps({'module':m,'status':'failed'},sort_keys=True),flush=True)
                    else:
                        try:
                            request=memory_retry_request(m,nodes[m],m in strict_roots,queue_started)
                            retry_pending[m]=request;pending.add(m)
                            retry_ledger[m]={'status':'requested','requested_unix_time':time.time(),
                                'baseline_memory_mib':request['baseline_memory_mib'],'retry_memory_mib':MEMORY_RETRY_MIB,
                                'failed_receipt_sha256':request['failed_receipt_sha256'],
                                'failed_log_sha256':request['failed_log_sha256'],'history':request['history']}
                            print('MEMORY_RETRY_REQUEST '+json.dumps({'module':m,**retry_ledger[m]},sort_keys=True),flush=True)
                        except Exception as error:
                            print('NO_MEMORY_RETRY '+m+': '+str(error),flush=True)
                            failed=True
            if failed:
                for m in retry_pending:
                    if retry_ledger[m]['status']=='requested':retry_ledger[m]['status']='cancelled-after-fatal-failure'
            checkpoint()
            if failed and not running:return 1
    return int(failed)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('targets',nargs='*');p.add_argument('--jobs',type=int,default=3);p.add_argument('--plan',action='store_true');p.add_argument('--strict',action='store_true');p.add_argument('--env',action='store_true');p.add_argument('--cache',action='store_true');a=p.parse_args()
    if a.env:print(json.dumps({k:ENV[k] for k in ['PATH','LEAN_PATH','LEAN_SRC_PATH','MATHLIB_CACHE_DIR']},indent=2));sys.exit(0)
    if a.cache:
        cmd=[str(LEAN),'--run',str(ROOTS[PACKAGES.index('mathlib')+1]/'Cache/Main.lean'),'get']+a.targets
        sys.exit(subprocess.run(cmd,cwd=REPO,env=ENV).returncode)
    sys.exit(run(a.targets,a.jobs,set(a.targets) if a.strict else set(),a.plan))
