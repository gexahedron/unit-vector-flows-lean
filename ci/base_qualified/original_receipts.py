"""Verbatim receipt/certificate validator functions from the accepted original producer.

This is a separately reviewed control library, not execution of the old guarded
runner. Initialization is explicit and has no source/output mutation. The old
branch-specific top-level guard and scheduling/build code are not imported.
See control-lineage.json for exact original hashes and function ranges.
"""
import base64, hashlib, json, math, os, pathlib, re

def initialize(repo, toolchain, original_spec, policy, environment):
    global BASE, REPO, LEAN, TOOLCHAIN, ROOTS, BUILDROOTS, SHARED_BUILDS, BUILTIN
    global LOGS, RECEIPTS, REUSED, ENV, CONFIGS, SOURCE_REPLAY_POLICY, SOURCE_REPLAY_SCHEMA
    global _SOURCE_REPLAY_NODES, _SOURCE_REPLAY_AFFECTED, COMPILER_SHA
    global OWNED_STRICT_MODULES, FROZEN_FRONTIER_RESOURCE_MODULES, FROZEN_FRESH_RESOURCE_MODULES
    global MEMORY_RETRY_SCHEMA, MEMORY_RETRY_MIB, MEMORY_RETRY_AVAILABLE_MIB, MEMORY_FAILURE_LOG
    global MAX_RETRY_RECEIPT_BYTES, MAX_RETRY_LOG_BYTES
    REPO=pathlib.Path(repo);BASE=REPO.parent;TOOLCHAIN=pathlib.Path(toolchain);LEAN=TOOLCHAIN/'bin/lean'
    packages=[p['name'] for p in json.loads((REPO/'lake-manifest.json').read_text())['packages']]
    ROOTS=[REPO]+[REPO/'.lake/packages'/p for p in packages]
    BUILDROOTS=[p/'.lake/build/lib/lean' for p in ROOTS];SHARED_BUILDS=[];BUILTIN=TOOLCHAIN/'lib/lean'
    LOGS=BASE/'build/logs';RECEIPTS=BASE/'build/receipts';REUSED=BASE/'build/reused'
    ENV=dict(environment);CONFIGS=[REPO/p for p in ['lean-toolchain','lake-manifest.json','lakefile.toml']]
    SOURCE_REPLAY_POLICY=pathlib.Path(policy);SOURCE_REPLAY_SCHEMA='recursive-source-dag-sha256-v1'
    _SOURCE_REPLAY_NODES={};_SOURCE_REPLAY_AFFECTED=set();COMPILER_SHA=sha(LEAN)
    OWNED_STRICT_MODULES=set(original_spec['targets'])
    FROZEN_FRONTIER_RESOURCE_MODULES=set(original_spec['resource_adjustments'])
    FROZEN_FRESH_RESOURCE_MODULES=set(original_spec['fresh_resource_adjustments'])
    MEMORY_RETRY_SCHEMA='gexahedron.lean-memory-retry/v1';MEMORY_RETRY_MIB=10000;MEMORY_RETRY_AVAILABLE_MIB=12048
    MEMORY_FAILURE_LOG=(b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: "
        b"excessive memory consumption detected at 'interpreter' "
        b"(potential solution: increase memory consumption threshold)")
    MAX_RETRY_RECEIPT_BYTES=4*1024*1024;MAX_RETRY_LOG_BYTES=4096

def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()

def module_memory_mib(module):
    if module in OWNED_STRICT_MODULES or module in FROZEN_FRONTIER_RESOURCE_MODULES or module in FROZEN_FRESH_RESOURCE_MODULES:return 10000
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

def outputs(out):
    return [out, pathlib.Path(str(out)+'.private'),pathlib.Path(str(out)+'.server'),out.with_suffix('.ir'),out.with_suffix('.ilean'),out.with_suffix('.ir.sig')]

def effective_output(module,out):
    if out.exists():return out
    if module.startswith(('JainFirst','TauCeti')):return out
    rel=pathlib.Path(*module.split('.')).with_suffix('.olean')
    for shared in SHARED_BUILDS:
        candidate=shared/rel
        if all(p.exists() for p in outputs(candidate)):return candidate
    return out

def snapshot(node):
    paths=[node['source']]+CONFIGS
    for m in node['imports']:
        src,out,_=locate(m)
        if src is not None:
            out=effective_output(m,out)
            paths += [src] + [p for p in outputs(out) if p.exists()]
    return {str(p):sha(p) for p in paths}

def local_receipt_current(module,node,strict):
    """Require exact inputs AND outputs. Call only once all dependencies are valid."""
    p=RECEIPTS/(module+'.json')
    if not p.exists():return False
    try:
        q=json.loads(p.read_text())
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
