#!/usr/bin/env python3
"""New raw-namespace admission and eight-root replay; no Lake cache acceptance.

The three historical independent reviewer bodies were not recovered. This is a
new gate: authenticate two original provider archives, preserve historical paths
and receipts, independently recompute the current source DAG/certificates and
all input/output identities, then invoke the unchanged common fresh checker.
Pure historical resource validators remain byte-pinned by the original packet.
Mathematical/original-contract and executed-artifact review remain separate.
"""
from __future__ import annotations
import argparse
import base64
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import time
import zipfile

REPOSITORY = 'gexahedron/unit-vector-flows-lean'
REPOSITORY_ID = 1477884363
BRANCH = 'codex/base-index-two-breaking-20261209'
ACTION = 'ordinary-low-dimensional-compactification--base-index-two-breaking'
PREFIX = 'JainFirst.Unconditional.NativeBaseIndexTwoBreaking.'
OWNERS = tuple(PREFIX + n for n in ('KernelBound','Isolation','Smooth','Profiles','Main','Consumer','Audit','CompleteAudit'))
OLD_SOURCE = 'de5089ee81553babc17553653851f0e280eb4d7b'
OLD_HELPER = 'fbbf32c1d43697557d080f4bb86dd741a955aad2'
BASE = Path('/workspace/scratch/33b22a72589c')
LOGICAL_REPO = BASE / 'unit-vector-flows-lean'
TOOLCHAIN = Path('/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux')
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
PARTS = ('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig')
CONFIGS = ('lean-toolchain','lakefile.toml','lake-manifest.json')
RAW = {'id':16088095840,'run':47872824380,'head':'740d065b5ac7ff05c9ae60d60820421196e7a9a1',
       'bytes':1266494339,'sha256':'47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544',
       'name':'base-conservation-project-checkpoint-47872824380-1','workflow':'.github/workflows/base-conservation-validation.yml'}
OLD = {'id':16132823973,'run':47977004173,'head':OLD_HELPER,'bytes':106344704,
       'sha256':'00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d',
       'name':'jain-f409-base-qualified-evidence-47977004173-1','workflow':'.github/workflows/jain-f409-base-qualified.yml'}
RAW_GZIP_SHA = '727a78b9bbb3f3e57a906aa2ffc3508fa22d478c7a80480e765c830946dfcef8'
RAW_INVENTORY_SHA = '2d1f1dff00973d665d4596296c91774c8f407378a8e2ee52589469b52a3a7649'
RECIPES_SHA = '9ff83f0625da9cd267da01e9cddc64e2b09363905556d993fd1bd831914dcecb'
HASH = re.compile(r'[0-9a-f]{64}\Z')
MODULE = re.compile(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), 'Missing/linked file: ' + str(path))
    before = path.stat()
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1024*1024), b''):
            h.update(block)
    after = path.stat()
    sig = lambda s: (s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    require(sig(before)==sig(after), 'File changed while hashing: '+str(path))
    return h.hexdigest()


def canonical(name):
    require(isinstance(name,str) and name and name.isascii() and len(name)<=1024
            and all(32<=ord(c)<127 for c in name) and '\\' not in name and ':' not in name,
            'Invalid archive name')
    p = PurePosixPath(name)
    require(not p.is_absolute() and p.as_posix()==name and all(x not in ('','.','..') for x in name.split('/')),
            'Noncanonical archive name: '+name)
    return name


def loads(raw):
    def unique(pairs):
        d = {}
        for k,v in pairs:
            require(k not in d, 'Duplicate JSON key: '+k)
            d[k] = v
        return d
    def invalid(value):
        raise ValueError('Nonfinite JSON number: '+value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def read(path):
    return loads(Path(path).read_bytes())


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    raw = json.dumps(value,sort_keys=True,indent=2).encode()+b'\n'
    with path.open('xb') as f:
        f.write(raw)


def physical(root, name):
    path = root / canonical(name)
    for p in (path,*path.parents):
        if p==root or root in p.parents:
            require(not p.is_symlink(), 'Linked path: '+str(p))
    require(path.resolve().is_relative_to(root.resolve()), 'Path escapes owned root')
    return path


def stop_process_group(proc):
    if proc.poll() is not None:return
    try:os.killpg(proc.pid,signal.SIGTERM)
    except ProcessLookupError:return
    try:proc.wait(timeout=5)
    except subprocess.TimeoutExpired:
        try:os.killpg(proc.pid,signal.SIGKILL)
        except ProcessLookupError:pass
        proc.wait()


def run_process(args, cwd=None, env=None, capture=False):
    proc=subprocess.Popen(list(map(str,args)),cwd=cwd,env=env,text=True,
                          stdout=subprocess.PIPE if capture else None,start_new_session=True)
    try:
        output,_=proc.communicate()
        require(proc.returncode==0,'Child command failed: '+str(args[0]))
        return output.strip() if capture else ''
    except BaseException:
        stop_process_group(proc)
        raise


def command(args, cwd=None, env=None):
    return run_process(args,cwd,env,True)


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name,path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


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
            and command(['git','rev-parse','HEAD'],repo)==args.source,'Exact source checkout required')
    command(['git','diff','--exit-code','HEAD','--'],repo)
    spec = read(repo/args.contribution)
    require(spec['action']==ACTION and len(spec['roots']+spec['audits'])==8
            and set(spec['roots']+spec['audits'])==set(OWNERS)
            and set(spec['audits'])=={PREFIX+'Audit',PREFIX+'CompleteAudit'},'Exact eight-root scope required')
    return repo, repo/'.base-breaking-recovery-ci', spec


def current_controls(repo, source, contribution):
    paths=('tools/lean/base_breaking_recovery_20261209.py',
           'tools/lean/base_breaking_recovery_pack_20261209.py',
           'tools/lean/ci.py','tools/lean/lean_gate.py',
           '.github/workflows/base-breaking-recovery-20261209.yml',str(contribution))
    files={}
    for name in paths:
        path=physical(repo,name)
        raw=path.read_bytes()
        original=subprocess.check_output(['git','show',source+':'+name],cwd=repo,
            env=dict(os.environ,GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0'))
        require(raw==original,'Executable control differs from source Git blob: '+name)
        files[name]={'path':str(path),'sha256':sha(path),
                     'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
    return {'source_commit':source,'repository_root':str(repo),'files':files}


def verify_controls(binding):
    repo=Path(binding['repository_root']);source=binding['source_commit']
    require(command(['git','rev-parse','HEAD'],repo)==source,'Control checkout HEAD changed')
    for name,row in binding['files'].items():
        path=physical(repo,name)
        require(str(path)==row['path'] and sha(path)==row['sha256'],'Executable control changed: '+name)
        raw=path.read_bytes()
        require(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==row['git_blob']
                and subprocess.check_output(['git','show',source+':'+name],cwd=repo,
                    env=dict(os.environ,GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0'))==raw,
                'Control/Git blob binding changed: '+name)


def executed_workflow(repo, source, state):
    path='.github/workflows/base-breaking-recovery-20261209.yml'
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


def provider(state, label, pin):
    api = state/'qualification/provider'
    api.mkdir(parents=True,exist_ok=True)
    prefix = 'repos/'+REPOSITORY+'/actions/'
    run = loads(subprocess.check_output(['gh','api',prefix+'runs/'+str(pin['run'])+'/attempts/1']))
    artifact = loads(subprocess.check_output(['gh','api',prefix+'artifacts/'+str(pin['id'])]))
    require(run['id']==pin['run'] and run['run_attempt']==1 and run['head_sha']==pin['head']
            and run['status']=='completed' and run['conclusion']=='success' and run['path']==pin['workflow']
            and run['repository']['full_name']==run['head_repository']['full_name']==REPOSITORY
            and run['repository']['id']==run['head_repository']['id']==REPOSITORY_ID,
            'Historical producer identity differs')
    require(artifact['id']==pin['id'] and artifact['name']==pin['name']
            and artifact['expired'] is False and artifact['size_in_bytes']==pin['bytes']
            and artifact['digest']=='sha256:'+pin['sha256']
            and artifact['workflow_run']['id']==pin['run']
            and artifact['workflow_run']['head_sha']==pin['head']
            and artifact['workflow_run']['repository_id']==artifact['workflow_run']['head_repository_id']==REPOSITORY_ID,
            'Historical artifact identity differs')
    write(api/(label+'-run.json'),run)
    write(api/(label+'-artifact.json'),artifact)
    path = state/'downloads'/(label+'.zip')
    path.parent.mkdir(parents=True,exist_ok=True)
    h,total = hashlib.sha256(),0
    proc = subprocess.Popen(['gh','api',prefix+'artifacts/'+str(pin['id'])+'/zip'],stdout=subprocess.PIPE)
    try:
        with path.open('xb') as f:
            for block in iter(lambda:proc.stdout.read(1024*1024),b''):
                total += len(block)
                require(total<=pin['bytes'],'Provider download exceeds pinned size')
                h.update(block); f.write(block)
        require(proc.wait()==0 and total==pin['bytes'] and h.hexdigest()==pin['sha256'],
                'Provider archive hash/size differs')
    finally:
        if proc.poll() is None:
            proc.kill();proc.wait()
    return path


def unpack_old(path, target):
    require(not target.exists(),'Refusing old evidence directory reuse')
    target.mkdir()
    with zipfile.ZipFile(path) as z:
        infos = z.infolist()
        require(len(infos)==len({i.filename for i in infos})==8601
                and sum(i.file_size for i in infos)==637655625,'Original evidence inventory differs')
        inventory = loads(z.read('inventory.json'))
        require(inventory['source_commit']==OLD_SOURCE
                and set(inventory['files'])=={i.filename for i in infos}-{'inventory.json'},
                'Original evidence manifest differs')
        for info in infos:
            name = canonical(info.filename)
            require(not info.is_dir() and stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG),
                    'Nonregular old evidence ZIP member')
            h,total = hashlib.sha256(),0
            output = physical(target,name);output.parent.mkdir(parents=True,exist_ok=True)
            with z.open(info) as source,output.open('xb') as f:
                for block in iter(lambda:source.read(1024*1024),b''):
                    total += len(block);h.update(block);f.write(block)
            if name!='inventory.json':
                require(inventory['files'][name]=={'bytes':total,'sha256':h.hexdigest()},
                        'Original evidence member differs: '+name)
    require(read(target/'producer.json')['source_commit']==OLD_SOURCE,'Old proof source differs')
    controls = read(target/'controls/control-files.json')
    for name,h in controls['files'].items():
        require(Path(name).name==name and sha(target/'controls'/name)==h,'Pinned producer control differs')
    return read(target/'controls/expected-sources.json')


def prepare_workspace(repo, source):
    require(not BASE.exists() and not TOOLCHAIN.exists(),'Refusing existing historical workspace/toolchain')
    require(shutil.disk_usage(BASE.parent).free>=24_000_000_000,'Insufficient isolated runner disk reserve')
    BASE.mkdir()
    command(['git','worktree','add','--detach',LOGICAL_REPO,source],repo)
    prefix = Path(command(['lean','--print-prefix'],repo)).resolve()
    require(sha(prefix/'bin/lean')==COMPILER,'Pinned compiler differs')
    TOOLCHAIN.parent.mkdir(parents=True,exist_ok=True)
    shutil.copytree(prefix,TOOLCHAIN,copy_function=lambda a,b:os.link(Path(a).resolve(strict=True),b),symlinks=False)
    require(sha(TOOLCHAIN/'bin/lean')==COMPILER,'Historical-path compiler clone differs')
    (BASE/'build').mkdir()


def environment():
    env = os.environ.copy()
    for key in list(env):
        if key.startswith(('MATHLIB_CACHE_','LAKE_CACHE_')) or key in {
            'LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_CONFIG','LAKE_ARTIFACT_CACHE',
            'LAKE_RESTORE_ARTIFACTS','LEAN','JAIN_REAL_LEAN','JAIN_LEAN_CACHE'}:
            env.pop(key)
    packages = [p['name'] for p in read(LOGICAL_REPO/'lake-manifest.json')['packages']]
    roots = [LOGICAL_REPO]+[LOGICAL_REPO/'.lake/packages'/p for p in packages]
    env.update(PATH=str(TOOLCHAIN/'bin')+os.pathsep+env.get('PATH',''),
               LEAN_PATH=os.pathsep.join(str(p/'.lake/build/lib/lean') for p in roots),
               LEAN_SRC_PATH=os.pathsep.join(map(str,roots)),LEAN_NUM_THREADS='1',
               LEAN=str(TOOLCHAIN/'bin/lean'),JAIN_REAL_LEAN=str(TOOLCHAIN/'bin/lean'))
    return env


def packages(old, state):
    manifest = read(LOGICAL_REPO/'lake-manifest.json')
    roots = LOGICAL_REPO/'.lake/packages';roots.mkdir(parents=True)
    require(len(manifest['packages'])==10,'Unexpected package lock inventory')
    identities = {}
    for row in manifest['packages']:
        require(row['type']=='git' and row.get('subDir') is None
                and row['url'].startswith('https://github.com/'),'Unexpected locked package source')
        path = roots/row['name']
        command(['git','init',path]);command(['git','remote','add','origin',row['url']],path)
        command(['git','fetch','--depth=1','--no-tags','origin',row['rev']],path)
        command(['git','checkout','--detach',row['rev']],path)
        require(command(['git','rev-parse','HEAD'],path)==row['rev'],'Package checkout differs')
        identities[row['name']]={'revision':row['rev'],'url':row['url']}
    tau_shared = roots/'TauCeti/.lake/packages'
    tau_shared.parent.mkdir(exist_ok=True)
    require(not tau_shared.exists() and not tau_shared.is_symlink(),'Unexpected nested package namespace')
    tau_shared.symlink_to(roots,target_is_directory=True)
    write(state/'qualification/package-identities.json',identities)


def initialize_legacy(old):
    legacy = load_module('base_original_receipts',old/'controls/original_receipts.py')
    legacy.initialize(LOGICAL_REPO,TOOLCHAIN,read(old/'controls/original-producer-scope.json'),
                      old/'controls/transitive-source-replay-policy.json',environment())
    recipes = load_module('base_historical_recipes',old/'controls/historical_recipes.py')
    authority = recipes.HistoricalRecipeAuthority(legacy,old/'controls/historical-recipes.json',
                   expected_sha256=RECIPES_SHA,expected_current_proof=OLD_SOURCE)
    require(sha(old/'controls/expected-sources.json')==authority.table['current_expected_sources_sha256'],
            'Historical scope/table binding differs')
    legacy.receipt_memory_mib = authority.receipt_memory_mib
    return legacy,authority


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
    require(set(expected)==selected,'External exact source closure differs from original')
    for m in selected:
        n=nodes[m];row=expected[m]
        require(sha(n['source'])==row['source_sha256'],'External source differs: '+m)
        for part,path in zip(PARTS,legacy.outputs(n['output'])):
            item=row['artifacts'][part]
            require(item['path']==str(path) and sha(path)==item['sha256']
                    and path.stat().st_size==item['bytes'],'External official six-part cache differs: '+m)
    write(state/'qualification/external-cache.json',{
        'modules':len(selected),'all_six_original_parts_match':True,'proof_source_build_fallback':False,
        'original_inventory_sha256':sha(old/'ci-bootstrap/external-artifacts.json')})


def exact_headers(nodes, legacy, old, state):
    parser=state/'ImportHeaders.lean'
    shutil.copyfile(old/'controls/ImportHeaders.lean.txt',parser)
    expected_parser=sha(old/'controls/ImportHeaders.lean.txt')
    require(sha(parser)==expected_parser,'Actual import parser bytes differ')
    out={};log=state/'qualification/import-parser.log'
    with log.open('xb') as errors:
        proc=subprocess.Popen([str(TOOLCHAIN/'bin/lean'),'-j1','-M1024','--run',str(parser)],
            cwd=state,env=dict(environment(),LEAN_PATH=str(TOOLCHAIN/'lib/lean')),
            stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=errors,text=True,bufsize=1,start_new_session=True)
        try:
            for m,n in sorted(nodes.items()):
                h=sha(n['source']);proc.stdin.write(str(n['source'])+'\n');proc.stdin.flush()
                line=proc.stdout.readline();require(line,'Actual Lean import parser stopped')
                row=loads(line);require(row['ok'] and sha(n['source'])==h,'Import parser failure/source drift')
                effective=[r[0] for r in row['imports'] if legacy.locate(r[0])[0] is not None]
                require(effective==[d for d in n['imports'] if legacy.locate(d)[0] is not None]
                        and all(d in nodes for d in effective),'Incomplete or reordered import DAG: '+m)
                out[m]={'source_sha256':h,'imports':row['imports']}
        finally:
            proc.stdin.close()
            try:proc.wait(timeout=30)
            except BaseException:
                stop_process_group(proc);raise
    require(proc.returncode==0 and sha(parser)==expected_parser,'Actual import parser failed or changed')
    write(state/'qualification/exact-imports.json',{'parser_sha256':sha(parser),'modules':out})


def restore_raw(zip_path, old, spec, state):
    transport=load_module('base_checkpoint_transport',old/'controls/checkpoint_transport.py')
    with zipfile.ZipFile(zip_path) as z:
        require(z.namelist()==['archive.json','inventory.json','project-checkpoint.tar.gz'],
                'Raw ZIP entry inventory differs')
        inventory_bytes=z.read('inventory.json')
        require(hashlib.sha256(inventory_bytes).hexdigest()==RAW_INVENTORY_SHA,'Raw inventory hash differs')
        inventory=loads(inventory_bytes);transport.validate_inventory(inventory)
        require(loads(z.read('archive.json'))==transport.ARCHIVE,'Raw archive metadata differs')
        h=hashlib.sha256()
        with z.open('project-checkpoint.tar.gz') as f:
            for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
        require(h.hexdigest()==RAW_GZIP_SHA,'Raw inner gzip differs')
        present=set(spec['dependencies'])&set(inventory['accepted_modules'])
        missing=set(spec['dependencies'])-present
        require(missing<=set(spec['source_replay']['mandatory']),'Unplanned missing baseline module')
        wanted={'build/ci-cache-pin.json'}
        for m in present:wanted.update(transport.module_files(m))
        for name in inventory['files']:
            if name.startswith('build/receipts/history/'):
                bits=name.rsplit('/',1)[1].rsplit('.',2)
                if len(bits)==3 and bits[0] in present:wanted.add(name)
        seen=set();total=0
        with z.open('project-checkpoint.tar.gz') as compressed,tarfile.open(fileobj=compressed,mode='r|gz') as tar:
            for item in tar:
                name=canonical(item.name)
                require(item.isfile() and not item.issym() and not item.islnk() and not item.sparse
                        and not any('sparse' in k.lower() for k in item.pax_headers) and name not in seen,
                        'Nonregular/linked/duplicate raw member')
                seen.add(name)
                expected={'bytes':len(inventory_bytes),'sha256':RAW_INVENTORY_SHA} if name=='inventory.json' else inventory['files'].get(name)
                require(expected is not None and item.size==expected['bytes'],'Uninventoried/raw size mismatch')
                f=tar.extractfile(item);h=hashlib.sha256();count=0
                output=physical(BASE,name) if name in wanted else None
                if output is not None:output.parent.mkdir(parents=True,exist_ok=True)
                handle=output.open('xb') if output is not None else None
                try:
                    for block in iter(lambda:f.read(1024*1024),b''):
                        count+=len(block);require(count<=item.size,'Raw member exceeded declared size');h.update(block)
                        if handle:handle.write(block)
                finally:
                    f.close()
                    if handle:handle.close()
                require(count==expected['bytes'] and h.hexdigest()==expected['sha256'],'Raw member hash differs: '+name)
                if name!='inventory.json':total+=count
        require(seen==set(inventory['files'])|{'inventory.json'} and total==inventory['uncompressed_bytes'],
                'Incomplete full raw checkpoint stream')
    write(state/'qualification/raw-stream.json',{'files':len(inventory['files']),'bytes':total,
        'original_inventory_sha256':RAW_INVENTORY_SHA,'all_members_rehashed':True,
        'selected_modules':sorted(present),'missing_modules':sorted(missing),'no_owned_outputs_restored':True})
    return inventory


def snapshot_certificates(dag, configs):
    """Exactly the historical recursive-source-DAG payload; immutable batch only."""
    indices={m:i for i,m in enumerate(dag)};memo={};bits={};visiting=set()
    def certificate(m):
        if m in memo:return memo[m]
        require(m not in visiting,'Source DAG cycle')
        visiting.add(m)
        if m not in dag:payload={'builtin':m,'compiler':COMPILER};mask=0
        else:
            r=dag[m];pairs=[];mask=1<<indices[m]
            for d in r['imports']:
                pairs.append([d,certificate(d)]);mask|=bits[d]
            payload={'module':m,'source':r['source'],'source_sha256':r['source_sha256'],
                     'configuration':configs,'packageConfiguration':r['packageConfiguration'],
                     'packageOptions':r['packageOptions'],'compiler':COMPILER,'imports':pairs}
        memo[m]=hashlib.sha256(json.dumps(payload,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        bits[m]=mask;visiting.remove(m);return memo[m]
    result={}
    for m in dag:
        result[m]={'schema':'recursive-source-dag-sha256-v1','module':m,
                   'sha256':certificate(m),'source_modules':bits[m].bit_count()}
    return result


def verify_source_replay(q, cert, package_options):
    replay=q.get('sourceReplay',{})
    require(replay.get('kind')=='fresh-compiler' and type(replay.get('strictInvocation')) is bool
            and replay['before']==replay['after']==cert
            and all(type(replay.get(k)) in (int,float) and math.isfinite(replay[k]) and replay[k]>0
                    for k in ('started_unix_time','finished_unix_time'))
            and replay['started_unix_time']<=replay['finished_unix_time']
            and q['warningAsError']==(replay['strictInvocation'] or '-DwarningAsError=true' in package_options),
            'Forced transitive source certificate differs: '+cert['module'])


def admit(nodes, legacy, authority, old, spec, state, inventory):
    deps=set(spec['dependencies']);owners=set(OWNERS)
    require({m for m,n in nodes.items() if n['root']==LOGICAL_REPO}==deps|owners,
            'Current complete project closure differs from 3570+8 scope')
    require(len(deps)==3570 and not deps&owners,'Dependency scope differs')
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
    for m in rebuilt:
        for part,path in zip(PARTS,legacy.outputs(nodes[m]['output'])):
            source=old/'dependency-outputs'/Path(*m.split('.')).with_suffix(part)
            require(source.is_file(),'Missing original dependency overlay')
            if path.exists():
                rel=path.relative_to(BASE).as_posix()
                require(rel in inventory['files'] and sha(path)==inventory['files'][rel]['sha256'],
                        'Unexpected baseline overlay target')
                path.unlink()
            path.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,path)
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
    require(set(dag)-set(dag_old['nodes'])=={PREFIX+'CompleteAudit'}
            and set(dag_old['nodes'])<=set(dag),'Source DAG changed beyond added exhaustive audit')
    affected=legacy.configure_source_replay(nodes)&deps
    require(affected==set(spec['source_replay']['affected']),'Original forced replay policy differs')
    # Batch memoization is confined to this fully frozen admission snapshot.
    # Source/compiled/config/control snapshots are checked again before and after fresh compilation.
    certificates=snapshot_certificates(dag,configs)
    reports={};control_values={}
    for path in (old/'controls').rglob('*'):
        if path.is_file():control_values[str(path)]=sha(path)
    for m in authority.table['entries']:
        authority.classification(m,nodes[m],read(BASE/'build/receipts'/(m+'.json')))
    old_final=read(old/'raw-namespace-final.json')
    for m in sorted(deps):
        n=nodes[m]
        fresh=m in rebuilt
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
        reports[m]={'receipt_sha256':sha(receipt),'log_sha256':sha(log),'source_sha256':source_values[str(n['source'])],
                    'certificate':cert,'origin':'authenticated-22-overlay' if fresh else 'authenticated-original',
                    'memory_mib':memory,'valid':True}
    require(len(authority.observations)==5,'All five exact historical resource recipes must be recognized')
    controls=read(state/'qualification/current-controls.json');verify_controls(controls)
    frozen={**source_values,**compiled,**control_values,
            **{row['path']:row['sha256'] for row in controls['files'].values()},
            str(state/'ImportHeaders.lean'):sha(state/'ImportHeaders.lean')}
    for path in [old/'source-dag-final.json',old/'raw-namespace-final.json',old/'dependency-replay.json',
                 old/'ci-bootstrap/external-artifacts.json']:
        frozen[str(path)]=sha(path)
    write(state/'qualification/frozen-inputs.json',frozen)
    write(state/'qualification/current-source-dag.json',dag)
    write(state/'qualification/historical-recipes.json',authority.report())
    report={'schema':'base-breaking-new-raw-namespace-admission-20261209/v1','status':'namespace-qualified-for-fresh-owned-checks',
        'source_commit':command(['git','rev-parse','HEAD'],LOGICAL_REPO),'old_proof_source':OLD_SOURCE,
        'project_dependencies':len(deps),'external_source_modules':len(nodes)-len(deps)-8,
        'old_dependency_overlay_modules':sorted(rebuilt),'owned_roots':list(OWNERS),'compiler_sha256':COMPILER,
        'project_namespace_files':sorted(expected),
        'source_and_compiled_inputs_sha256':sha(state/'qualification/frozen-inputs.json'),
        'actual_import_parser_sha256':sha(state/'ImportHeaders.lean'),
        'exact_import_inventory_sha256':sha(state/'qualification/exact-imports.json'),'modules':reports,
        'old_independent_reviewers_recovered':False,'lake_incremental_claim':False,'mathematical_acceptance':False}
    write(state/'qualification/admission.json',report)
    return report


def verify_frozen(state):
    report=read(state/'qualification/admission.json')
    verify_controls(read(state/'qualification/current-controls.json'))
    frozen=read(state/'qualification/frozen-inputs.json')
    library=LOGICAL_REPO/'.lake/build/lib/lean'
    entries=list((library/'JainFirst').rglob('*'))+list(library.glob('JainFirst.*'))
    require(not (library/'JainFirst').is_symlink() and not any(p.is_symlink() for p in entries)
            and {str(p) for p in entries if p.is_file()}==set(report['project_namespace_files']),
            'Qualified project namespace acquired missing/linked/extra outputs')
    require(sha(state/'qualification/frozen-inputs.json')==report['source_and_compiled_inputs_sha256'],
            'Frozen input inventory changed')
    require(sha(TOOLCHAIN/'bin/lean')==COMPILER and all(sha(p)==h for p,h in frozen.items()),
            'Qualified namespace/source/configuration/compiler moved')


def prepare(args,repo,state,spec):
    require(not state.exists(),'Refusing existing recovery state')
    state.mkdir();(state/'qualification').mkdir()
    write(state/'qualification/current-controls.json',current_controls(repo,args.source,args.contribution))
    write(state/'producer.json',{'source_commit':args.source,'action':ACTION,'helper_sha256':sha(Path(__file__)),
        'ci':{k:os.environ.get(k) for k in ('GITHUB_REPOSITORY','GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','GITHUB_WORKFLOW_SHA','GITHUB_EVENT_NAME')}})
    executed_workflow(repo,args.source,state)
    old_zip=provider(state,'old-qualified',OLD)
    old=state/'downloads/old-proof';oldspec=unpack_old(old_zip,old)
    require(oldspec['source_commit']==OLD_SOURCE and oldspec['action']==ACTION,'Original scope differs')
    prepare_workspace(repo,args.source)
    for p,h in oldspec['configuration_files'].items():require(sha(LOGICAL_REPO/p)==h,'Root configuration differs')
    for m in set(OWNERS)-{PREFIX+'CompleteAudit'}:
        p=m.replace('.','/')+'.lean';require(sha(LOGICAL_REPO/p)==oldspec['files'][p],'Original proof source changed')
    packages(old,state)
    legacy,authority=initialize_legacy(old)
    nodes=legacy.closure(OWNERS)
    external(nodes,legacy,old,state)
    exact_headers(nodes,legacy,old,state)
    raw_zip=provider(state,'raw-export',RAW)
    inventory=restore_raw(raw_zip,old,oldspec,state)
    admit(nodes,legacy,authority,old,oldspec,state,inventory)
    verify_frozen(state)
    write(state/'prepared.json',{'source_commit':args.source,'logical_repo':str(LOGICAL_REPO),'status':'ready-for-owned-fresh-checks'})


def check(args,repo,state,spec):
    require(read(state/'prepared.json')['source_commit']==args.source,'Prepared source differs')
    require(command(['git','rev-parse','HEAD'],LOGICAL_REPO)==args.source,'Logical source changed')
    verify_frozen(state)
    ci=load_module('base_current_common_ci',repo/'tools/lean/ci.py')
    identity=ci.identity(LOGICAL_REPO)
    require(identity['compiler_sha256']==COMPILER,'Common fresh checker compiler differs')
    value=ci.plan(LOGICAL_REPO,contribution=LOGICAL_REPO/args.contribution)
    require(set(value['roots'])==set(OWNERS) and value['source_commit']==args.source,'Fresh plan scope/source differs')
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
        require(ci.identity(LOGICAL_REPO)==identity,'Compiler/configuration identity changed')
        summary['status']='strict-roots-passed-review-required' if code==0 else 'failed'
    finally:
        if summary['status']=='running':summary['status']='interrupted-or-invalidated'
        summary.update(exit_code=code,finished_unix=time.time())
        ci.write_json(run/'summary.json',summary);ci.write_json(state/'latest.json',{'run':str(run),'status':summary['status']})
    require(code==0,'Fresh eight-root replay failed')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',default='.')
    p.add_argument('--source',required=True)
    p.add_argument('--contribution',required=True)
    sub=p.add_subparsers(dest='command',required=True)
    sub.add_parser('prepare');sub.add_parser('check')
    pack=sub.add_parser('package');pack.add_argument('--output',required=True)
    args=p.parse_args();repo,state,spec=guard(args)
    try:
        if args.command=='prepare':prepare(args,repo,state,spec)
        elif args.command=='check':check(args,repo,state,spec)
        else:
            controls=current_controls(repo,args.source,args.contribution);verify_controls(controls)
            helper=load_module('base_recovery_pack',repo/'tools/lean/base_breaking_recovery_pack_20261209.py')
            helper.package(repo,state,Path(args.output).resolve(),args.source,Path(args.contribution))
            verify_controls(controls)
    except BaseException as error:
        if state.is_dir():
            failure=state/('failure-'+args.command+'.json')
            if not failure.exists():write(failure,{'status':'failed-or-interrupted','source_commit':args.source,
                'operation':args.command,'error':str(error),'exception':type(error).__name__,
                'mathematical_acceptance':False})
        raise


def interrupted(signum, _frame):
    raise SystemExit(128+signum)


if __name__=='__main__':
    signal.signal(signal.SIGTERM,interrupted)
    main()
