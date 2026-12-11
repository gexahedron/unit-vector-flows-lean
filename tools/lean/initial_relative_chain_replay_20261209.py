#!/usr/bin/env python3
"""PR185 only: exclude both owners, re-admit the inherited subset, then check two roots.

The immutable executed base gate supplies pure transport/receipt algorithms;
its eight proof owners are never dependencies here. Original receipts and paths
remain unchanged. This named replay makes no Lake or mathematical acceptance.
"""
from __future__ import annotations
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import signal
import stat
import subprocess
import sys
import tarfile
import time
import types
import zipfile

REPOSITORY = 'gexahedron/unit-vector-flows-lean'
REPOSITORY_ID = 1477884363
BRANCH = 'codex/initial-relative-chain-law-20261209'
ACTION = 'ordinary-low-dimensional-compactification--initial-local-relative-law'
IMPLEMENTATION = 'JainFirst.Pairwise.NativeAllStageRetainedConservation'
AUDIT = 'JainFirst.Unconditional.InitialRelativeChainLaw.Audit'
OWNERS = (IMPLEMENTATION,AUDIT)
EXISTING_OWNERS = {IMPLEMENTATION}
NEW_OWNERS = {AUDIT}
PROOF_SOURCE = 'c9582cb65a7071cc947e2654d7a3dbe921a23a90'
PROOF_HASHES = {
    IMPLEMENTATION:'f0be22fb3016aa099cc42e1444ec5bcffa9d8cdf3fe8bcba8c4869d8251a2758',
    AUDIT:'7da299554862c061fd166df3085c3b4558ac69503a8470b0f1ac3e6b2db76052'}
CONTRIBUTION = 'ci/lean/contributions/initial-relative-chain-law-20261209.json'
CONTRIBUTION_SHA = '890bb6d22a96a226bca4c079916da9cab471e68431ffea45a7c8ef297cfc9673'
REQUIRED_PUBLIC = {
    IMPLEMENTATION+'.requiredAllStageIndex':'definition',
    **{IMPLEMENTATION+'.'+name:'theorem' for name in (
        'requiredAllStageIndex_base','requiredAllStageIndex_proper',
        'retainedAllStageIndex_eq_requiredAllStageIndex',
        'allStage_lowDim_selected_conservation_of_requiredIndex',
        'allStage_lowDim_conservation_of_requiredIndex',
        'selectedWeightOrder_with_originalPacket_retainedIndex')}}
# Rejection-only source-bound inventory; no native receipt discharges Linux checks.
EXPECTED_DECLARATIONS = {**REQUIRED_PUBLIC,
    **{IMPLEMENTATION+'.requiredAllStageIndex._proof_'+str(i):'theorem' for i in range(1,13)},
    IMPLEMENTATION+'.requiredAllStageIndex.eq_1':'theorem'}
HELPER = 'tools/lean/initial_relative_chain_replay_20261209.py'
PACKER = 'tools/lean/initial_relative_chain_pack_20261209.py'
WORKFLOW = '.github/workflows/initial-relative-chain-replay-20261209.yml'
COMMON_HASHES = {
    'tools/lean/ci.py':'8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be',
    'tools/lean/lean_gate.py':'83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e'}
BASE_SOURCE = '302100deefd4ac931e732174e2081ee67ed6f142'
BASE_WORKFLOW_SOURCE = '3ba41da38d9ba3479885c9b3f994891c4361ba78'
BASE_HELPER = 'tools/lean/base_breaking_recovery_20261209.py'
BASE_HELPER_SHA = '11a0353a8c20769e38c57126e9dce67948464885613e9af2f25f975043c94d28'
BASE_HELPER_BLOB = 'c5d5821c68e16862d20322f2a0df6f47c4642063'
BASE_MANIFEST_SHA = '97b8144c740c4b113ba16894b0c4ae54bc7d5f2c1632f79936535d807868de61'
BASE_ARCHIVE_SHA = '4d3018627f94b9a99ae63f4e0bcb834ab10f0e0c780cbfbdec2b1d787e7b1dd2'
BASE_DAG_SHA = '9c37b945de3ddae71f0e8c4f18eb65559e468d84d0f881f8128d7bc2b1361485'
BASE_ADMISSION_SHA = 'ce8370b9460e014eecf0cdba11e68760e348aa8c21801d8661dfcf3cede0d2da'
BASE_PIN = {'id':16329980048,'run':48389201775,'head':BASE_SOURCE,'bytes':11863226,
    'sha256':'bd649b0c9bf80bba3f5543bc45b0b0aa0071f7bcbcd8c31419f454cd4d9cba6e',
    'name':'base-index-two-breaking-recovery-20261209-48389201775-1',
    'workflow':'.github/workflows/base-breaking-recovery-20261209.yml'}


def require(ok, message):
    if not ok: raise ValueError(message)


def loads(raw):
    def unique(pairs):
        value = {}
        for key,item in pairs:
            require(key not in value, 'Duplicate JSON key')
            value[key] = item
        return value
    def invalid(_): raise ValueError('Nonfinite JSON number')
    return json.loads(raw,object_pairs_hook=unique,parse_constant=invalid)


def read(path):
    require(Path(path).is_file() and not Path(path).is_symlink(),'Missing/linked control')
    return loads(Path(path).read_bytes())


def activate_support(path):
    """Only a byte-pinned, source-bound immutable module may execute as support."""
    path=Path(path)
    require(path.is_file() and not path.is_symlink(),'Missing/linked immutable support')
    raw=path.read_bytes()
    require(hashlib.sha256(raw).hexdigest()==BASE_HELPER_SHA
            and hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==BASE_HELPER_BLOB,
            'Immutable base support differs')
    module=types.ModuleType('executed_base_admission_support');module.__file__=str(path)
    exec(compile(raw,str(path),'exec'),module.__dict__)
    names=('sha','canonical','write','physical','stop_process_group','run_process','command','load_module',
           'verify_controls','provider','unpack_old','prepare_workspace','environment','packages',
           'initialize_legacy','exact_headers','restore_raw','snapshot_certificates','verify_source_replay',
           'verify_frozen','BASE','LOGICAL_REPO','TOOLCHAIN','COMPILER','PARTS','CONFIGS','RAW','OLD','OLD_SOURCE')
    globals().update({name:getattr(module,name) for name in names})
    return module


def bootstrap_support(state):
    """Fetch one immutable Git source before using its authenticated provider API."""
    target=state/'qualification/support';target.mkdir(parents=True,exist_ok=False)
    response=loads(subprocess.check_output(['gh','api','repos/'+REPOSITORY+'/contents/'+BASE_HELPER+'?ref='+BASE_SOURCE]))
    require(response['path']==BASE_HELPER and response['sha']==BASE_HELPER_BLOB
            and response['encoding']=='base64','Immutable support Git API identity differs')
    raw=base64.b64decode(response['content'].replace('\n',''),validate=True)
    require(len(raw)<=64*1024 and hashlib.sha256(raw).hexdigest()==BASE_HELPER_SHA,'Immutable support source differs')
    path=target/'base-admission.py';path.write_bytes(raw)
    activate_support(path)
    write(target/'git-source-response.json',response)
    write(target/'binding.json',{'source_commit':BASE_SOURCE,'path':BASE_HELPER,
          'git_blob':BASE_HELPER_BLOB,'sha256':BASE_HELPER_SHA,'only_pure_algorithms_reused':True})


def executed_base_packet(path, state):
    """Rehash every original small-packet member; extract metadata and controls only."""
    target=state/'downloads/base-executed';require(not target.exists(),'Refusing base-packet reuse');target.mkdir()
    with zipfile.ZipFile(path) as z:
        infos=z.infolist()
        require([i.filename for i in infos]==['evidence.tar.gz','evidence.sha256','manifest.json']
                and all(not i.is_dir() and stat.S_IFMT(i.external_attr>>16) in (0,stat.S_IFREG) for i in infos),
                'Executed base ZIP inventory/type differs')
        raw=z.read('manifest.json');require(hashlib.sha256(raw).hexdigest()==BASE_MANIFEST_SHA,'Base manifest differs')
        manifest=loads(raw)
        require(manifest['source_commit']==BASE_SOURCE and manifest['build_status']=='strict-roots-passed-review-required'
                and len(manifest['files'])==99 and manifest['uncompressed_bytes']==72314764
                and len(manifest['owned_roots'])==8 and manifest['successful_fresh_roots']==manifest['owned_roots']
                and manifest['remaining_failing_roots']==[],'Executed base packet was not the pinned successful producer')
        require(z.read('evidence.sha256')==(BASE_ARCHIVE_SHA+'  evidence.tar.gz\n').encode(),'Base archive checksum differs')
        h=hashlib.sha256()
        with z.open('evidence.tar.gz') as f:
            for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
        require(h.hexdigest()==BASE_ARCHIVE_SHA,'Base inner archive differs')
        seen=set();total=0
        with z.open('evidence.tar.gz') as compressed,tarfile.open(fileobj=compressed,mode='r|gz') as tar:
            for item in tar:
                name=canonical(item.name)
                require(item.isfile() and not item.issym() and not item.islnk() and not item.sparse
                        and not any('sparse' in k.lower() for k in item.pax_headers) and name not in seen,
                        'Nonregular/linked/duplicate base packet member')
                seen.add(name)
                expected={'bytes':len(raw),'sha256':BASE_MANIFEST_SHA} if name=='manifest.json' else manifest['files'].get(name)
                require(expected is not None and item.size==expected['bytes'],'Base packet size/inventory differs')
                selected=name.startswith(('qualification/','source/tools/lean/')) or name in {'manifest.json','run/strict-results.json','run/summary.json'}
                output=physical(target,name) if selected else None
                if output:output.parent.mkdir(parents=True,exist_ok=True)
                handle=output.open('xb') if output else None
                h=hashlib.sha256();count=0
                try:
                    with tar.extractfile(item) as f:
                        for block in iter(lambda:f.read(1024*1024),b''):
                            count+=len(block);require(count<=item.size,'Base member grew');h.update(block)
                            if handle:handle.write(block)
                finally:
                    if handle:handle.close()
                require(count==expected['bytes'] and h.hexdigest()==expected['sha256'],'Base member hash differs')
                if name!='manifest.json':total+=count
        require(seen==set(manifest['files'])|{'manifest.json'} and total==manifest['uncompressed_bytes'],'Base packet incomplete')
    require(sha(target/'source'/BASE_HELPER)==BASE_HELPER_SHA
            and sha(target/'qualification/current-source-dag.json')==BASE_DAG_SHA
            and sha(target/'qualification/admission.json')==BASE_ADMISSION_SHA,'Base algorithm/namespace identity differs')
    admission=read(target/'qualification/admission.json');workflow=read(target/'qualification/executed-workflow-identity.json')
    require(admission['source_commit']==BASE_SOURCE and admission['project_dependencies']==3570
            and admission['compiler_sha256']==COMPILER and len(admission['modules'])==3570
            and admission['status']=='namespace-qualified-for-fresh-owned-checks'
            and workflow['executed_workflow_commit']==BASE_WORKFLOW_SOURCE,'Executed base qualification binding differs')
    write(state/'qualification/base-executed-binding.json',{'run':BASE_PIN['run'],'attempt':1,
          'artifact':BASE_PIN['id'],'source_commit':BASE_SOURCE,'executed_workflow_commit':BASE_WORKFLOW_SOURCE,
          'provider_sha256':BASE_PIN['sha256'],'manifest_sha256':BASE_MANIFEST_SHA,
          'inner_archive_sha256':BASE_ARCHIVE_SHA,'admission_sha256':BASE_ADMISSION_SHA,
          'source_dag_sha256':BASE_DAG_SHA,'base_proof_owners_are_not_dependencies':True,
          'acceptance':'namespace provenance only; no mathematical acceptance transferred'})
    return target


def guard(args):
    repo = Path(args.repo).resolve()
    require(platform.system()=='Linux' and platform.machine()=='x86_64'
            and os.environ.get('GITHUB_ACTIONS')=='true'
            and os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted'
            and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY,
            'Only the isolated owned Linux runner may materialize/replay this namespace')
    event = os.environ.get('GITHUB_EVENT_NAME')
    if event=='pull_request':
        pr = read(os.environ['GITHUB_EVENT_PATH'])['pull_request']
        require(pr['head']['ref']==BRANCH and pr['head']['sha']==args.source
                and pr['head']['repo']['full_name']==REPOSITORY
                and pr['base']['repo']['full_name']==REPOSITORY and pr['base']['ref']=='main'
                and pr['head']['repo']['id']==pr['base']['repo']['id']==REPOSITORY_ID,
                'Unexpected source branch/base/fork')
    else:
        require(event=='workflow_dispatch' and os.environ.get('GITHUB_REF')=='refs/heads/'+BRANCH
                and args.source==os.environ.get('GITHUB_SHA'),
                'Unexpected dispatch')
    require(re.fullmatch(r'[0-9a-f]{40}',args.source)
            and subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo).decode().strip()==args.source,'Exact source checkout required')
    subprocess.check_call(['git','diff','--exit-code','HEAD','--'],cwd=repo)
    require(args.contribution==CONTRIBUTION
            and hashlib.sha256((repo/CONTRIBUTION).read_bytes()).hexdigest()==CONTRIBUTION_SHA,
            'Exact committed two-root contribution bytes required')
    spec = read(repo/args.contribution)
    require(spec['action']==ACTION and len(spec['roots']+spec['audits'])==2
            and set(spec['roots']+spec['audits'])==set(OWNERS)
            and set(spec['audits'])=={AUDIT},'Exact two-root scope required')
    return repo, repo/'.initial-relative-chain-replay-ci', spec

def current_controls(repo, source, contribution):
    paths=(HELPER,PACKER,'tools/lean/ci.py','tools/lean/lean_gate.py',WORKFLOW,str(contribution))
    files={}
    for name in paths:
        path=physical(repo,name)
        raw=path.read_bytes()
        require(name not in COMMON_HASHES or hashlib.sha256(raw).hexdigest()==COMMON_HASHES[name],
                'Common fresh checker differs from executed base source')
        original=subprocess.check_output(['git','show',source+':'+name],cwd=repo,
            env=dict(os.environ,GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0'))
        require(raw==original,'Executable control differs from source Git blob: '+name)
        files[name]={'path':str(path),'sha256':sha(path),
                     'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
    return {'source_commit':source,'repository_root':str(repo),'files':files}

def executed_workflow(repo, source, state):
    path=WORKFLOW
    executed=os.environ.get('GITHUB_WORKFLOW_SHA','')
    require(re.fullmatch(r'[0-9a-f]{40}',executed),'Missing executed workflow commit')
    raw=subprocess.check_output(['gh','api','repos/'+REPOSITORY+'/contents/'+path+'?ref='+executed])
    response=loads(raw)
    require(response['path']==path and response['encoding']=='base64','Executed workflow API shape differs')
    content=base64.b64decode(response['content'].replace('\n',''),validate=True)
    require(content==(repo/path).read_bytes()
            and hashlib.sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest()==response['sha'],
            'Executed workflow differs from reviewed source Git blob')
    write(state/'qualification/executed-workflow-response.json',response)
    write(state/'qualification/executed-workflow-identity.json',{
        'source_commit':source,'executed_workflow_commit':executed,'event_commit':os.environ.get('GITHUB_SHA'),
        'workflow_ref':os.environ.get('GITHUB_WORKFLOW_REF'),'workflow_path':path,
        'workflow_git_blob':response['sha'],'workflow_sha256':hashlib.sha256(content).hexdigest(),
        'source_and_workflow_commits_are_distinct_roles':True,'mathematical_acceptance':False})

def external(nodes, legacy, old, state):
    selected = {m for m,n in nodes.items() if n['root']!=LOGICAL_REPO}
    mathlib = {m for m in selected if nodes[m]['root'].name!='TauCeti'}
    tau = selected-mathlib
    def frontier(group):
        imported = {d for m in group for d in nodes[m]['imports'] if d in group}
        return sorted(group-imported)
    env = environment()
    env.update(MATHLIB_CACHE_DIR=str(BASE/'build/mathlib-cache'),MATHLIB_CACHE_PARALLEL_MAX='8',
               LAKE_CACHE_DIR=str(BASE/'build/lake-cache'),LAKE_RESTORE_ARTIFACTS='true')
    calls = [[TOOLCHAIN/'bin/lake','--no-cache','exe','cache','get',
              '--repo=leanprover-community/mathlib4','--cache-from=master',*frontier(mathlib)]]
    config = state/'qualification/lake-config.toml'
    config.write_text('cache.defaultService = "tauceti-public"\n\n[[cache.service]]\nname = "tauceti-public"\nkind = "s3"\nartifactEndpoint = "https://cache.taucetiproject.org/artifacts"\nrevisionEndpoint = "https://cache.taucetiproject.org/revisions"\n')
    for index,args in enumerate(calls):
        run_process(args,cwd=LOGICAL_REPO,env=env)
    env['LAKE_CONFIG']=str(config)
    tau_root=LOGICAL_REPO/'.lake/packages/TauCeti'
    revision=next(p['rev'] for p in read(LOGICAL_REPO/'lake-manifest.json')['packages'] if p['name']=='TauCeti')
    run_process([str(TOOLCHAIN/'bin/lake'),'cache','get','--mappings-only','--service=tauceti-public',
                    '--repo=TauCetiProject/TauCeti','--rev='+revision,'--toolchain=leanprover/lean4:v4.36.0'],
                   cwd=tau_root,env=env)
    run_process([str(TOOLCHAIN/'bin/lake'),'--no-build','--try-cache','build',
                    *('+'+m+':olean' for m in frontier(tau))],cwd=tau_root,env=env)
    expected=read(old/'ci-bootstrap/external-artifacts.json')
    require(len(selected)==8292 and len(expected)==8295 and selected<set(expected),
            'External current closure is not the expected strict subset of the original official cache')
    for m in selected:
        n=nodes[m];row=expected[m]
        require(sha(n['source'])==row['source_sha256'],'External source differs: '+m)
        for part,path in zip(PARTS,legacy.outputs(n['output'])):
            item=row['artifacts'][part]
            require(item['path']==str(path) and sha(path)==item['sha256']
                    and path.stat().st_size==item['bytes'],'External official six-part cache differs: '+m)
    write(state/'qualification/external-cache.json',{
        'modules':len(selected),'original_modules':len(expected),'excluded_original_modules':sorted(set(expected)-selected),
        'all_six_original_parts_match':True,'proof_source_build_fallback':False,
        'original_inventory_sha256':sha(old/'ci-bootstrap/external-artifacts.json')})

def admit(nodes, legacy, authority, old, spec, state, inventory, executed):
    deps=set(spec['dependencies']);owners=set(OWNERS)
    require({m for m,n in nodes.items() if n['root']==LOGICAL_REPO}==deps|owners,
            'Current complete project closure differs from exact3331+2 scope')
    require(len(deps)==3331 and not deps&owners
            and not any(m.startswith('JainFirst.Unconditional.NativeBaseIndexTwoBreaking.') for m in deps),
            'Dependency scope differs or introduces a base proof owner')
    for m,row in spec['dependencies'].items():
        n=nodes[m]
        require(sha(n['source'])==row['sha256'] and hashlib.sha1(b'blob '+str(n['source'].stat().st_size).encode()+b'\0'+n['source'].read_bytes()).hexdigest()==row['git_blob'],
                'Inherited source differs: '+m)
        require(sorted({d for d in n['imports'] if d in deps|owners})==row['project_imports'],
                'Inherited project import graph differs: '+m)
    replay=read(old/'dependency-replay.json')
    rebuilt=set(replay['rebuilt'])
    require(replay['status']=='bounded-dependency-replay-passed' and len(rebuilt)==22
            and set(spec['source_replay']['mandatory'])<=rebuilt<=set(spec['source_replay']['allowed_frontier']),
            'Original bounded replay frontier differs')
    selected_overlays=rebuilt&deps
    require(not selected_overlays,'This named subset unexpectedly requires an old overlay')
    owned_outputs={str(p) for m in owners for p in legacy.outputs(nodes[m]['output'])}
    require(not any(Path(p).exists() or Path(p).is_symlink() for p in owned_outputs),
            'A cached existing/new owned output leaked into the inherited namespace')
    expected={str(p) for m in deps for p in legacy.outputs(nodes[m]['output'])}
    library=LOGICAL_REPO/'.lake/build/lib/lean'
    actual={str(p) for p in (library/'JainFirst').rglob('*') if p.is_file()}
    actual.update(str(p) for p in library.glob('JainFirst.*') if p.is_file())
    require(actual==expected and all(not Path(p).is_symlink() for p in actual),
            'Project namespace has missing/linked/unowned/extra outputs')
    dag_old=read(old/'source-dag-final.json');dag={};configs={str(LOGICAL_REPO/p):sha(LOGICAL_REPO/p) for p in CONFIGS}
    source_values=dict(configs);compiled={};root_configs={}
    for m,n in nodes.items():
        root=str(n['root'])
        if root not in root_configs:root_configs[root]=legacy.package_configuration(n)
        row={'module':m,'source':str(n['source']),'source_sha256':sha(n['source']),
             'root':root,'packageConfiguration':root_configs[root],
             'packageOptions':legacy.package_options(m,n),'imports':n['imports']}
        dag[m]=row;source_values[str(n['source'])]=row['source_sha256'];source_values.update(row['packageConfiguration'])
        if m not in owners:
            for path in legacy.outputs(n['output']):compiled[str(path)]=sha(path)
        if m in dag_old['nodes']:require(dag_old['nodes'][m]==row,'Current complete source DAG differs: '+m)
    require(set(dag)-set(dag_old['nodes'])==NEW_OWNERS
            and owners&set(dag_old['nodes'])==EXISTING_OWNERS,
            'Existing implementation/new audit source-owner classification differs')
    base_dag=read(executed/'qualification/current-source-dag.json')
    base_admission=read(executed/'qualification/admission.json')
    require(all(dag[m]==base_dag[m] for m in set(dag)-NEW_OWNERS)
            and (deps|EXISTING_OWNERS)<=set(base_admission['modules']),'Current inherited source DAG is outside executed base qualification')
    affected=legacy.configure_source_replay(nodes)&deps
    require(affected==set(spec['source_replay']['affected'])&deps and len(affected)==39,
            'Original forced replay subset differs')
    # Batch memoization is confined to this fully frozen admission snapshot.
    # Source/compiled/config/control snapshots are checked again before and after fresh compilation.
    certificates=snapshot_certificates(dag,configs)
    reports={};control_values={}
    for path in (old/'controls').rglob('*'):
        if path.is_file():control_values[str(path)]=sha(path)
    selected_recipes=set(authority.table['entries'])&deps
    require(len(authority.table['entries'])==5 and not selected_recipes,
            'This named subset unexpectedly uses an exceptional resource recipe')
    for m in sorted(selected_recipes):
        authority.classification(m,nodes[m],read(BASE/'build/receipts'/(m+'.json')))
    old_final=read(old/'raw-namespace-final.json')
    for m in sorted(deps):
        n=nodes[m]
        fresh=m in selected_overlays
        receipt=old/('dependency-receipts' if fresh else 'original-receipts')/(m+'.json')
        log=old/('dependency-logs' if fresh else 'original-logs')/(m+'.log')
        q=read(receipt)
        control_values[str(receipt)]=sha(receipt);control_values[str(log)]=sha(log)
        if fresh:
            ci=q['ciExecution'];producer=read(old/'producer.json')['producer']
            require(ci['GITHUB_REPOSITORY']==REPOSITORY and ci['GITHUB_RUN_ID']==str(OLD['run'])
                    and ci['GITHUB_RUN_ATTEMPT']=='1' and ci['GITHUB_SHA']==producer['GITHUB_SHA']
                    and ci['GITHUB_WORKFLOW_SHA']==producer['GITHUB_WORKFLOW_SHA'],
                    'Dependency overlay producer identity differs')
        if not fresh:
            original=BASE/'build/receipts'/(m+'.json')
            require(receipt.read_bytes()==original.read_bytes(),'Original receipt bytes differ from raw exporter')
        inputs={str(n['source']):source_values[str(n['source'])],**configs}
        for d in n['imports']:
            if d in nodes:
                dn=nodes[d];inputs[str(dn['source'])]=source_values[str(dn['source'])]
                inputs.update({str(p):compiled[str(p)] for p in legacy.outputs(dn['output'])})
        parts={str(p):compiled[str(p)] for p in legacy.outputs(n['output'])}
        require(type(q['exit_code']) is int and q['exit_code']==0 and q['stable'] is True
                and q['all_six_artifacts'] is True and q.get('verificationKind') is None
                and q['module']==m and q['source_and_imports_before']==q['source_and_imports_after']==inputs
                and q['artifacts']==parts and q['log_sha256']==sha(log)
                and q['compilerDistribution']=={'release':'v4.36.0','lean_binary_sha256':COMPILER},
                'Receipt/source/import/output/compiler/log currentness failed: '+m)
        memory=10000 if fresh else legacy.receipt_memory_mib(m,n,q)
        if 'memoryRetry' in q:
            _,raw_retry,log_retry=legacy.retry_embedded_failure(m,n,q['memoryRetry'])
            for key,data in [('receipt',raw_retry),('log',log_retry)]:
                history=Path(q['memoryRetry']['history'][key]['path'])
                require(history.is_relative_to(BASE/'build/receipts/history') and history.read_bytes()==data,
                        'Original embedded retry/history bytes differ')
                control_values[str(history)]=sha(history)
        require(type(q['warningAsError']) is bool and q['command']==legacy.compiler_command(m,n,q['warningAsError'],memory)
                and q['cwd']==str(LOGICAL_REPO) and q['packageOptions']==legacy.package_options(m,n)
                and q['packageConfiguration']==legacy.package_configuration(n),'Exact historical compiler recipe differs: '+m)
        cert=None
        if m in affected:
            cert=certificates[m]
            verify_source_replay(q,cert,legacy.package_options(m,n))
        require(old_final['modules'][m]['inputs']==inputs and old_final['modules'][m]['artifacts']==parts,
                'Old qualification row differs from independently recomputed current row')
        previous=base_admission['modules'][m]
        require(previous['receipt_sha256']==sha(receipt) and previous['log_sha256']==sha(log)
                and previous['source_sha256']==source_values[str(n['source'])]
                and previous['certificate']==cert and previous['valid'] is True,
                'Receipt/certificate differs from executed base qualification')
        reports[m]={'receipt_sha256':sha(receipt),'log_sha256':sha(log),'source_sha256':source_values[str(n['source'])],
                    'certificate':cert,'origin':'authenticated-22-overlay' if fresh else 'authenticated-original',
                    'memory_mib':memory,'valid':True}
    require(set(authority.observations)==selected_recipes,'Historical resource-recipe intersection differs')
    controls=read(state/'qualification/current-controls.json');verify_controls(controls)
    logical_controls=read(state/'qualification/logical-controls.json');verify_controls(logical_controls)
    frozen={**source_values,**compiled,**control_values,
            **{row['path']:row['sha256'] for row in controls['files'].values()},
            **{row['path']:row['sha256'] for row in logical_controls['files'].values()},
            str(state/'ImportHeaders.lean'):sha(state/'ImportHeaders.lean')}
    for path in [old/'source-dag-final.json',old/'raw-namespace-final.json',old/'dependency-replay.json',
                 old/'ci-bootstrap/external-artifacts.json']:
        frozen[str(path)]=sha(path)
    for path in (state/'qualification/support').rglob('*'):
        if path.is_file():frozen[str(path)]=sha(path)
    for name in ('manifest.json','qualification/admission.json','qualification/current-source-dag.json'):
        path=executed/name;frozen[str(path)]=sha(path)
    write(state/'qualification/current-source-dag.json',dag)
    write(state/'qualification/historical-recipes.json',authority.report())
    for path in (state/'qualification').rglob('*'):
        require(not path.is_symlink(),'Linked qualification control')
        if path.is_file():frozen[str(path)]=sha(path)
    write(state/'qualification/frozen-inputs.json',frozen)
    report={'schema':'initial-relative-chain-subset-admission-20261209/v1','status':'namespace-qualified-for-fresh-owned-checks',
        'source_commit':command(['git','rev-parse','HEAD'],LOGICAL_REPO),'old_proof_source':OLD_SOURCE,
        'project_dependencies':len(deps),'external_source_modules':len(nodes)-len(deps)-len(OWNERS),
        'old_dependency_overlay_available':sorted(rebuilt),'old_dependency_overlay_modules':sorted(selected_overlays),
        'historical_recipe_available':sorted(authority.table['entries']),'historical_recipe_modules':sorted(selected_recipes),
        'forced_source_certificate_modules':sorted(affected),'base_executed_binding_sha256':sha(state/'qualification/base-executed-binding.json'),'owned_roots':list(OWNERS),'compiler_sha256':COMPILER,
        'project_namespace_files':sorted(expected),
        'existing_owned_roots':sorted(EXISTING_OWNERS),'new_owned_roots':sorted(NEW_OWNERS),
        'excluded_owned_compiled_paths':sorted(owned_outputs),
        'old_existing_owner_receipt_discharges_fresh_owner':False,
        'source_and_compiled_inputs_sha256':sha(state/'qualification/frozen-inputs.json'),
        'actual_import_parser_sha256':sha(state/'ImportHeaders.lean'),
        'exact_import_inventory_sha256':sha(state/'qualification/exact-imports.json'),'modules':reports,
        'old_independent_reviewers_recovered':False,'lake_incremental_claim':False,'mathematical_acceptance':False}
    write(state/'qualification/admission.json',report)
    return report

def prepare(args,repo,state,spec):
    require(not state.exists(),'Refusing existing replay state')
    state.mkdir();(state/'qualification').mkdir()
    bootstrap_support(state)
    write(state/'qualification/current-controls.json',current_controls(repo,args.source,args.contribution))
    write(state/'producer.json',{'source_commit':args.source,'action':ACTION,'helper_sha256':sha(repo/HELPER),
        'proof_source':PROOF_SOURCE,'ci':{k:os.environ.get(k) for k in ('GITHUB_REPOSITORY','GITHUB_RUN_ID',
        'GITHUB_RUN_ATTEMPT','GITHUB_SHA','GITHUB_WORKFLOW_SHA','GITHUB_EVENT_NAME')}})
    executed_workflow(repo,args.source,state)
    executed=executed_base_packet(provider(state,'base-executed',BASE_PIN),state)
    old_zip=provider(state,'old-qualified',OLD)
    old=state/'downloads/old-proof';oldspec=unpack_old(old_zip,old)
    require(oldspec['source_commit']==OLD_SOURCE and len(oldspec['dependencies'])==3570
            and oldspec['action']=='ordinary-low-dimensional-compactification--base-index-two-breaking',
            'Original scope differs')
    prepare_workspace(repo,args.source)
    write(state/'qualification/logical-controls.json',current_controls(LOGICAL_REPO,args.source,args.contribution))
    for p,h in oldspec['configuration_files'].items():require(sha(LOGICAL_REPO/p)==h,'Root configuration differs')
    for m,h in PROOF_HASHES.items():
        require(sha(LOGICAL_REPO/(m.replace('.','/')+'.lean'))==h,'PR185 proof source changed')
    packages(old,state)
    legacy,authority=initialize_legacy(old)
    nodes=legacy.closure(OWNERS)
    deps={m for m,n in nodes.items() if n['root']==LOGICAL_REPO}-set(OWNERS)
    require(len(deps)==3331 and deps<=set(oldspec['dependencies']),'Not the exact qualified PR185 subset')
    scope=dict(oldspec,dependencies={m:oldspec['dependencies'][m] for m in sorted(deps)})
    external(nodes,legacy,old,state)
    exact_headers(nodes,legacy,old,state)
    raw_zip=provider(state,'raw-export',RAW)
    inventory=restore_raw(raw_zip,old,scope,state)
    admit(nodes,legacy,authority,old,scope,state,inventory,executed)
    verify_frozen(state)
    write(state/'prepared.json',{'source_commit':args.source,'logical_repo':str(LOGICAL_REPO),
          'status':'ready-for-owned-fresh-checks','inherited_project_modules':3331,'fresh_roots':2})


def reconcile_actual_audit(run):
    """Reconcile the actual Linux transcript, never a native or inherited receipt."""
    log=run/'logs'/(AUDIT+'.log')
    rows={tag:[] for tag in ('PUBLIC','AXIOMS','ORIGIN','TOTAL')}
    for line in log.read_text().splitlines():
        match=re.search(r'INITIAL_RELATIVE_CHAIN_LAW_(PUBLIC|AXIOMS|ORIGIN|TOTAL) (\{.*\})',line)
        if match:rows[match[1]].append(loads(match[2]))
    public,axioms=rows['PUBLIC'],rows['AXIOMS']
    require(len(public)==7 and len(axioms)==20 and len(rows['ORIGIN'])==len(rows['TOTAL'])==1,
            'Actual initial-law transcript must contain seven public heads and twenty declarations')
    require(len({r['name'] for r in public})==7 and len({r['name'] for r in axioms})==20
            and {r['name']:r['kind'] for r in public}==REQUIRED_PUBLIC
            and {r['name']:r['kind'] for r in axioms}==EXPECTED_DECLARATIONS,
            'Actual initial-law public names/kinds or complete declaration uniqueness differs')
    allowed={'propext','Classical.choice','Quot.sound'}
    require(all(r['module']==IMPLEMENTATION and r['private'] is False
                and r['exported'] is True and type(r['required_public']) is bool
                and r['required_public']==(r['name'] in REQUIRED_PUBLIC)
                and (r['name'] not in REQUIRED_PUBLIC or r['kind']==REQUIRED_PUBLIC[r['name']])
                and isinstance(r['axioms'],list) and set(r['axioms'])<=allowed for r in axioms),
            'Actual originating declaration/private/export/Std3 closure differs')
    require(all(r['module']==IMPLEMENTATION and isinstance(r['type'],str) and r['type'].strip()
                and type(r['type_fingerprint']) is int and 0<=r['type_fingerprint']<2**64 for r in public),
            'Actual required public type evidence is missing')
    observed=set().union(*(set(r['axioms']) for r in axioms))
    total=rows['TOTAL'][0];origin=rows['ORIGIN'][0]
    counts={'declarations':20,'private':0,'exported':20,'required_public':7,
            'required_theorems':6,'required_definitions':1,'required_inductives':0}
    require(type(total['modules']) is int and total['modules']==1 and origin['module']==IMPLEMENTATION
            and all(type(total[k]) is int and total[k]==v and type(origin[k]) is int and origin[k]==v for k,v in counts.items())
            and set(total['allowed_axioms'])==allowed
            and set(total['distinct_axioms'])==set(origin['distinct_axioms'])==observed,
            'Actual initial-law origin/total counts or recursive axiom summary differs')
    write(run/'actual-audit-reconciliation.json',{
        'schema':'initial-relative-chain-law-actual-linux-audit-20261209/v1',
        'status':'actual-count-kind-Std3-reconciled','origin':IMPLEMENTATION,
        'counts':counts,'required_public':REQUIRED_PUBLIC,'log_sha256':sha(log),
        'inherited_or_native_audit_substituted':False,
        'pretty_types_and_structural_fingerprints_are_not_semantic_certificates':True,
        'independent_actual_original_contract_review_required':True,'mathematical_acceptance':False})


def check(args,repo,state,spec):
    require(read(state/'prepared.json')['source_commit']==args.source,'Prepared source differs')
    require(command(['git','rev-parse','HEAD'],LOGICAL_REPO)==args.source,'Logical source changed')
    verify_frozen(state)
    ci=load_module('initial_law_current_common_ci',repo/'tools/lean/ci.py')
    identity=ci.identity(LOGICAL_REPO)
    require(identity['compiler_sha256']==COMPILER,'Common fresh checker compiler differs')
    value=ci.plan(LOGICAL_REPO,contribution=LOGICAL_REPO/args.contribution)
    require(set(value['roots'])==set(OWNERS) and value['source_commit']==args.source
            and value['action']==ACTION and value['audits']==spec['audits'],
            'Fresh plan action/audit/scope/source differs')
    run=state/'runs'/str(time.time_ns());run.mkdir(parents=True)
    plan=state/'plan.json';ci.write_json(plan,value);ci.write_json(run/'plan.json',value)
    summary={'schema':ci.SCHEMA,'identity':identity,'plan':value,'status':'running','acceptance':'none',
             'prerequisite_status':'independently-qualified-raw-namespace-no-Lake-claim','started_unix':time.time()}
    ci.write_json(run/'summary.json',summary)
    ci.write_json(state/'latest.json',{'run':str(run),'status':'running'})
    code=1
    try:
        os.environ.update(environment())
        available=next(int(s.split()[1])//1024 for s in Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:'))
        require(available>=12048,'Insufficient isolated fresh-worker memory admission')
        code=ci.strict_check(LOGICAL_REPO,state,plan,run,10000)
        verify_frozen(state)
        if code==0:reconcile_actual_audit(run)
        require(ci.identity(LOGICAL_REPO)==identity
                and command(['git','rev-parse','HEAD'],LOGICAL_REPO)==args.source,
                'Compiler/configuration/logical source identity changed')
        summary['status']='strict-roots-passed-review-required' if code==0 else 'failed'
    finally:
        if summary['status']=='running':summary['status']='interrupted-or-invalidated'
        summary.update(exit_code=code,finished_unix=time.time())
        ci.write_json(run/'summary.json',summary);ci.write_json(state/'latest.json',{'run':str(run),'status':summary['status']})
    require(code==0,'Fresh two-root replay failed')

def bound_packer(repo, source, contribution):
    """Use Git-bound current bytes even if prepare failed before support download."""
    names=(HELPER,PACKER,'tools/lean/ci.py','tools/lean/lean_gate.py',WORKFLOW,str(contribution))
    frozen={}
    for name in names:
        path=repo/name
        require(path.is_file() and not path.is_symlink()
                and all(not p.is_symlink() for p in path.parents if p==repo or repo in p.parents),
                'Missing/linked current control')
        raw=path.read_bytes()
        require(name not in COMMON_HASHES or hashlib.sha256(raw).hexdigest()==COMMON_HASHES[name],
                'Common fresh checker differs from executed base source')
        require(subprocess.check_output(['git','show',source+':'+name],cwd=repo)==raw,
                'Current control differs from source Git blob: '+name)
        frozen[name]=raw
    module=types.ModuleType('initial_law_replay_pack');module.__file__=str(repo/PACKER)
    exec(compile(frozen[PACKER],str(repo/PACKER),'exec'),module.__dict__)
    return module,frozen


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',default='.')
    parser.add_argument('--source',required=True)
    parser.add_argument('--contribution',required=True)
    sub=parser.add_subparsers(dest='command',required=True)
    sub.add_parser('prepare');sub.add_parser('check')
    pack=sub.add_parser('package');pack.add_argument('--output',required=True)
    args=parser.parse_args();repo,state,spec=guard(args)
    try:
        if args.command=='prepare':prepare(args,repo,state,spec)
        else:
            # Packaging remains available when prepare interrupted before support retrieval.
            support=state/'qualification/support/base-admission.py'
            if args.command=='check':
                require(support.is_file(),'Qualified support was not prepared')
                activate_support(support)
                check(args,repo,state,spec)
            else:
                module,frozen=bound_packer(repo,args.source,args.contribution)
                module.package(repo,state,Path(args.output).resolve(),args.source,Path(args.contribution))
                require(all((repo/name).read_bytes()==raw for name,raw in frozen.items()),
                        'Current controls changed while packaging')
    except BaseException as error:
        if state.is_dir():
            failure=state/('failure-'+args.command+'.json')
            if not failure.exists():failure.write_text(json.dumps({'status':'failed-or-interrupted',
                'source_commit':args.source,'operation':args.command,'error':str(error),
                'exception':type(error).__name__,'mathematical_acceptance':False},sort_keys=True,indent=2)+'\n')
        raise


def interrupted(signum, _frame):
    raise SystemExit(128+signum)


if __name__=='__main__':
    signal.signal(signal.SIGTERM,interrupted)
    main()

