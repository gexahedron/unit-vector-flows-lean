#!/usr/bin/env python3
"""Small exact-source compiler evidence; never a mathematical acceptance receipt.

The raw provider ZIPs and borrowed compiled namespace are deliberately omitted.
Their authenticated API identities and complete qualification inventories remain
in the packet. Partial/absent fresh runs retain their honest failure boundary.
"""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile

ACTION = 'ordinary-low-dimensional-compactification--initial-local-relative-law'
IMPLEMENTATION = 'JainFirst.Pairwise.NativeAllStageRetainedConservation'
AUDIT = 'JainFirst.Unconditional.InitialRelativeChainLaw.Audit'
OWNERS = {IMPLEMENTATION, AUDIT}
PARTS = {'.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig'}
CONFIGS = ('lean-toolchain','lakefile.toml','lake-manifest.json')
RAW_LIMIT, TRANSFER_LIMIT = 512*1024**2, 150*1024**2


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    require(path.is_file() and not path.is_symlink(), 'Missing/linked input: '+str(path))
    before = path.stat()
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):
            h.update(block)
    after = path.stat()
    sig = lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    require(sig(before)==sig(after), 'Input changed while hashing: '+str(path))
    return h.hexdigest()


def package(repo: Path, state: Path, output: Path, source: str, contribution: Path):
    repo, state, output = repo.resolve(), state.resolve(), output.resolve()
    require(re.fullmatch(r'[0-9a-f]{40}',source), 'Exact source commit required')
    git = lambda *args:subprocess.check_output(['git',*args],cwd=repo)
    require(git('rev-parse','HEAD').decode().strip()==source, 'Source checkout moved')
    require(not output.exists() and not output.is_relative_to(state) and output!=repo,
            'Refusing existing or self-containing evidence output')
    contribution = contribution if contribution.is_absolute() else repo/contribution
    contribution = contribution.relative_to(repo)
    spec = json.loads((repo/contribution).read_text())
    roots = sorted(spec['roots']+spec['audits'])
    require(spec['action']==ACTION and len(roots)==2 and set(roots)==OWNERS
            and spec['roots']==[IMPLEMENTATION] and spec['audits']==[AUDIT], 'Wrong owned scope')
    files = {}
    def add(name,path,boundary):
        path.relative_to(boundary)
        for p in (path,*path.parents):
            if p==boundary:
                break
            require(not p.is_symlink(), 'Linked evidence path: '+str(p))
        require(path.is_file() and not path.is_symlink() and name not in files,
                'Missing, repeated or nonregular evidence: '+name)
        files[name] = path
    owned = {m:m.replace('.','/')+'.lean' for m in roots}
    names = [*owned.values(),*CONFIGS,'tools/lean/initial_relative_chain_replay_20261209.py',
             'tools/lean/initial_relative_chain_pack_20261209.py','tools/lean/ci.py',
             'tools/lean/lean_gate.py','.github/workflows/initial-relative-chain-replay-20261209.yml',
             contribution.as_posix()]
    for name in names:
        add('source/'+name,repo/name,repo)
        require(git('show',source+':'+name)==(repo/name).read_bytes(), 'Source blob changed: '+name)
    source_hashes = {p:digest(repo/p) for p in owned.values()}
    qualification = state/'qualification'
    if qualification.exists():
        require(qualification.is_dir() and not qualification.is_symlink(), 'Linked qualification')
        for path in sorted(qualification.rglob('*')):
            require(not path.is_symlink(), 'Linked qualification input')
            if path.is_file():
                require(path.suffix in {'.json','.jsonl','.log','.txt','.toml','.py','.lean'},
                        'Non-metadata qualification payload: '+str(path))
                add('qualification/'+path.relative_to(qualification).as_posix(),path,state)
    for name in ('producer.json','prepared.json','plan.json','latest.json','ImportHeaders.lean','current-controls.json'):
        path = state/name
        if path.exists() or path.is_symlink():
            add('consumer/'+name,path,state)
    failures = []
    for path in sorted(state.glob('failure-*.json')):
        add('consumer/'+path.name,path,state)
        failure = json.loads(path.read_text())
        require(isinstance(failure,dict) and failure.get('source_commit')==source
                and failure.get('mathematical_acceptance') is False,
                'Failure context differs from this consumer')
        failures.append({'path':'consumer/'+path.name,'operation':failure.get('operation'),
                         'status':failure.get('status'),'exception':failure.get('exception')})
    if (state/'producer.json').is_file():
        producer = json.loads((state/'producer.json').read_text())
        require(producer['source_commit']==source and producer['action']==ACTION
                and producer['helper_sha256']==digest(repo/'tools/lean/initial_relative_chain_replay_20261209.py'),
                'Recorded source/helper producer differs')
    status, passed, strict_present = 'check-not-started', [], False
    latest = state/'latest.json'
    if latest.is_file():
        pointer = json.loads(latest.read_text())
        raw_run = Path(pointer['run'])
        require(raw_run.is_absolute() and not raw_run.is_symlink(), 'Invalid fresh run pointer')
        run = raw_run.resolve()
        require(run.parent==state/'runs' and run.is_dir(), 'Fresh run escaped the owned state')
        plan = json.loads((run/'plan.json').read_text())
        summary = json.loads((run/'summary.json').read_text())
        require(plan['source_commit']==source and plan['roots']==roots and plan['audits']==spec['audits']
                and summary['plan']==plan, 'Cannot package inherited/differently scoped fresh run')
        require(summary['identity']['configuration']=={p:digest(repo/p) for p in CONFIGS},
                'Fresh compiler configuration differs from current source')
        status = 'interrupted-with-unclosed-summary' if summary['status']=='running' else summary['status']
        records_path = run/'strict-results.json'
        if records_path.is_file():
            strict_present = True
            records = json.loads(records_path.read_text())
            require(records['audits']==spec['audits'] and len(records['records'])<=2
                    and len({r['module'] for r in records['records']})==len(records['records']),
                    'Repeated or wrong fresh receipt scope')
            for row in records['records']:
                module = row['module']
                require(module in OWNERS, 'Unexpected fresh root')
                if row.get('status')!='passed':
                    continue
                stem = 'strict/'+module.replace('.','/')
                expected = {stem+p for p in PARTS}
                require(row['exit_code']==0 and row['inputs_stable'] is True
                        and '-DwarningAsError=true' in row['compiler_command']
                        and row['source_sha256']==source_hashes[owned[module]]
                        and row['compiler_sha256']==summary['identity']['compiler_sha256']
                        and set(row['outputs_sha256'])==expected, 'Invalid passed fresh receipt')
                require(digest(run/'logs'/(module+'.log'))==row['log_sha256']
                        and all(digest(run/p)==h for p,h in row['outputs_sha256'].items()),
                        'Fresh log/output bytes differ')
                passed.append(module)
        for path in sorted(run.rglob('*')):
            relative = path.relative_to(run)
            if not path.is_file() and not path.is_symlink():
                continue
            if relative.parts[0]=='strict':
                if relative.as_posix() not in {'strict/'+m.replace('.','/')+p for m in roots for p in PARTS}:
                    continue
            else:
                require(relative.parts[0]=='logs' or (len(relative.parts)==1 and path.suffix=='.json'),
                        'Unexpected fresh run metadata: '+str(relative))
            add('run/'+relative.as_posix(),path,run)
        require(status!='strict-roots-passed-review-required' or (len(passed)==2 and summary['exit_code']==0),
                'Success summary omits a fresh owned root')
    recorded_run_status = summary['status'] if latest.is_file() else status
    # A recorded post-check admission/control failure must not survive as a
    # successful build merely because the strict compiler records had passed.
    if failures:
        status = ('invalidated-after-fresh-checks' if status=='strict-roots-passed-review-required'
                  else 'failed-or-interrupted')
    require(sum(path.stat().st_size for path in files.values())<=RAW_LIMIT,
            'Scoped evidence exceeds the 512MiB uncompressed bound')
    inventory = {name:{'bytes':path.stat().st_size,'sha256':digest(path)} for name,path in sorted(files.items())}
    total = sum(v['bytes'] for v in inventory.values())
    require(total<=RAW_LIMIT, 'Scoped evidence exceeds the 512MiB uncompressed bound')
    manifest = {'schema':'initial-relative-chain-replay-scoped-evidence-20261209/v1','action':ACTION,
        'source_commit':source,'source_sha256':source_hashes,'owned_roots':roots,'audit_roots':spec['audits'],
        'build_status':status,'recorded_run_status':recorded_run_status,'recorded_failures':failures,
        'strict_results_present':strict_present,'successful_fresh_roots':sorted(passed),
        'successful_fresh_roots_scope':'Per-root compiler receipts only; a recorded failure still invalidates overall build success',
        'fresh_run_not_invalidated':not failures,
        'remaining_failing_roots':sorted(OWNERS-set(passed)),
        'producer':{k:os.environ.get(k) for k in ('GITHUB_REPOSITORY','GITHUB_RUN_ID',
            'GITHUB_RUN_ATTEMPT','GITHUB_SHA','GITHUB_WORKFLOW_SHA','GITHUB_WORKFLOW_REF','GITHUB_EVENT_NAME')},
        'original_provider_references':[
            {'run':48389201775,'attempt':1,'artifact':16329980048,
             'url':'https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48389201775/artifacts/16329980048',
             'producer_head':'302100deefd4ac931e732174e2081ee67ed6f142',
             'proof_source':'302100deefd4ac931e732174e2081ee67ed6f142',
             'artifact_zip_sha256':'bd649b0c9bf80bba3f5543bc45b0b0aa0071f7bcbcd8c31419f454cd4d9cba6e',
             'inner_archive_sha256':'4d3018627f94b9a99ae63f4e0bcb834ab10f0e0c780cbfbdec2b1d787e7b1dd2'},
            {'run':47872824380,'attempt':1,'artifact':16088095840,
             'url':'https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47872824380/artifacts/16088095840',
             'producer_head':'740d065b5ac7ff05c9ae60d60820421196e7a9a1',
             'proof_source':'5a721bdc92ba8aeb715795b2772c69b81882ac71',
             'artifact_zip_sha256':'47c11f60c2c5ec7445ae2fa6d49da408e3475e04935d6988665c4748db4a6544'},
            {'run':47977004173,'attempt':1,'artifact':16132823973,
             'url':'https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47977004173/artifacts/16132823973',
             'producer_head':'fbbf32c1d43697557d080f4bb86dd741a955aad2',
             'proof_source':'de5089ee81553babc17553653851f0e280eb4d7b',
             'artifact_zip_sha256':'00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d'}],
        'borrowed_dependency_files_included':False,'raw_provider_archives_included':False,
        'lake_incremental_claim':False,'original_independent_reviewers_recovered':False,
        'acceptance':'compiler-evidence-only; independent mathematical, axiom and artifact review required',
        'files':inventory,'uncompressed_bytes':total}
    output.mkdir(parents=True,exist_ok=False)
    manifest_path = output/'manifest.json'
    manifest_path.write_text(json.dumps(manifest,sort_keys=True,indent=2)+'\n')
    archive = output/'evidence.tar.gz'
    with tarfile.open(archive,'w:gz',compresslevel=6) as tar:
        tar.add(manifest_path,arcname='manifest.json',recursive=False)
        for name,path in sorted(files.items()):
            tar.add(path,arcname=name,recursive=False)
            require(digest(path)==inventory[name]['sha256'], 'Evidence changed while packaging: '+name)
    require(archive.stat().st_size<=TRANSFER_LIMIT, 'Scoped evidence exceeds the 150MiB transfer bound')
    (output/'evidence.sha256').write_text(digest(archive)+'  evidence.tar.gz\n')
    print(json.dumps({'build_status':status,'files':len(files),'archive_bytes':archive.stat().st_size,
                      'remaining_failing_roots':manifest['remaining_failing_roots']}))
