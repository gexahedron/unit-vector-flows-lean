"""Independent, read-only re-verification of the immutable successful R9 artifact.

Recovery version 2: the historical checker 5df6f48e was lost in an executor reset.
This file is separately identified, reviewed and executed; it is not that original
file. Its source, import, receipt, output, exhaustive-audit and provider gates are
retained explicitly. No Lean compilation, cache adoption or action promotion occurs.
"""
import collections
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import zipfile

BASE = Path(__file__).resolve().parent
INPUT = Path(sys.argv[1]) if len(sys.argv) > 1 else BASE/'recovered-review-inputs.json'
SOURCE = '9ef05c01a9d3dcfee0b09093d1a284352b430094'
HELPER = '41e9b2fc0b6a7339448fcd939b7125e19c31d931'
RUN = '47818700065'
JOB = 146627349076
ARTIFACT = 16060845262
ARCHIVE_BYTES = 22627574
ARCHIVE_SHA = '96a66799fae6f2fa83ff3b06aab5be6e653b28031c4dc65c109e29857d69fe63'
SPEC_SHA = 'cae2a64e37026259c1ef6d00ebbe39c2eae35137770edb641a4fb15244265a9d'
LOG_SHA = '22896bf632f2af73605fe898f5ef4ccb6a2d4f9b804b02e542f89da9292126cd'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
REPO = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
LEAN = '/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
PARTS = {'.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig'}
HISTORICAL_CHECKER = '5df6f48e434de40e78ec4eb44b62e6ef414651603f10c1e6b67b7331c21980aa'
HISTORICAL_REPORT = '040f1bc17fa9aa8e71f73d27c43d8c9af4c80374c7c32ca46e3ca0a4ea4359d9'

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()

def require(test, message):
    if not test:
        raise ValueError(message)

def unique_json(raw):
    def pairs(xs):
        out = {}
        for k,v in xs:
            require(k not in out, 'Duplicate JSON key '+k)
            out[k] = v
        return out
    return json.loads(raw, object_pairs_hook=pairs)

def logged_json(log, marker):
    rows = [unique_json(line.split(marker+' ',1)[1])
            for line in log.splitlines() if marker+' ' in line]
    require(len(rows) == 1, 'Expected exactly one provider log record '+marker)
    return rows[0]

def validate_checkpoint(z, spec, remote):
    cp = spec['checkpoint']
    require(cp['run_id']==47806901646 and cp['artifact_id']==16055080682
            and cp['head_sha']=='6fd32ba5843e98061e05b980298298389500714a'
            and cp['run_conclusion']=='failure', 'Wrong checkpoint producer identity')
    run = remote['checkpoint_provider_run']
    require(run['id']==cp['run_id'] and run['run_attempt']==1
            and run['head_sha']==cp['head_sha'] and run['status']=='completed'
            and run['conclusion']==cp['run_conclusion'], 'Wrong checkpoint provider run')
    jobs = remote['checkpoint_provider_jobs']['jobs']
    require(remote['checkpoint_provider_jobs']['total_count']==len(jobs)==1,
            'Incomplete checkpoint provider jobs')
    job = jobs[0]
    require(job['id']==remote['checkpoint_provider_job_id']==146587057021
            and job['run_id']==cp['run_id'] and job['head_sha']==cp['head_sha']
            and job['status']=='completed' and job['conclusion']=='failure',
            'Wrong checkpoint producer job or suppressed failure')
    provider = remote['checkpoint_provider_artifact']
    require(provider['id']==cp['artifact_id'] and provider['expired'] is False
            and provider['size_in_bytes']==cp['archive_bytes']
            and provider['digest']=='sha256:'+cp['archive_sha256']
            and provider['workflow_run']['id']==cp['run_id']
            and provider['workflow_run']['head_sha']==cp['head_sha'],
            'Wrong checkpoint artifact provider identity')
    log = remote['checkpoint_provider_job_log']
    require(sha(log.encode())==remote['checkpoint_provider_job_log_sha256']
            =='7eeba4847188ab14d2e15cfd9d2d2566265fc02dcbadee6afb4908ae6cd70d3a',
            'Wrong independent checkpoint producer log')
    archive = logged_json(log, 'CONTINUATION_BOUNDARY_COLLAR_CHECKPOINT_ARCHIVE')
    marker = logged_json(log, 'CONTINUATION_BOUNDARY_COLLAR_CHECKPOINT_MARKER')
    require(archive['schema']=='jain-project-checkpoint-archive/v1'
            and archive['archive_bytes']==cp['tar_bytes']
            and archive['archive_sha256']==cp['tar_sha256']
            and archive['inventory_sha256']==cp['inventory_sha256']
            and archive['files']==cp['file_count']
            and archive['modules']==cp['module_count']
            and archive['uncompressed_bytes']==cp['uncompressed_bytes']
            and archive['export_run_id']==str(cp['run_id'])
            and archive['restored_cache_key']=='continuation-boundary-collar-artifact-run-'+str(cp['run_id']),
            'Checkpoint archive log/spec binding differs')
    require(cp['archive_sha256'] in log and str(cp['artifact_id']) in log
            and cp['head_sha'] in log, 'Checkpoint provider log omits immutable pins')
    adoption = unique_json(z.read('checkpoint-adoption.json'))
    require(adoption['schema']=='jain-continuation-boundary-collar-checkpoint-transport/v1'
            and adoption['archive_sha256']==cp['archive_sha256']
            and adoption['tar_sha256']==cp['tar_sha256']
            and adoption['inventory_sha256']==adoption['appended_inventory_sha256']==cp['inventory_sha256']
            and adoption['files_verified']==cp['file_count']
            and adoption['total_regular_members']==cp['file_count']+1
            and adoption['uncompressed_bytes']==cp['uncompressed_bytes'],
            'Checkpoint adoption transport record differs')
    for k in ['id','name','size_in_bytes','digest','expired','created_at','updated_at','expires_at','workflow_run']:
        require(adoption['provider'][k]==provider[k], 'Checkpoint adoption provider field differs '+k)
    require(unique_json(z.read('ci-cache-pin.json'))==spec['restore_marker']==marker==archive['producer_marker'],
            'Checkpoint restoration marker differs')
    require(marker['compiler_sha256']==COMPILER and marker['run_id']==str(cp['run_id'])
            and marker['run_attempt']=='1'
            and marker['source_commit']=='45ff6101f65d4d11c91a1ed86acc2b11501ed83c',
            'Wrong checkpoint compiler/source marker')
    return {'producer_run':cp['run_id'],'producer_conclusion':run['conclusion'],
            'producer_helper':cp['head_sha'],'provider_artifact':cp['artifact_id'],
            'archive_sha256':cp['archive_sha256'],'tar_sha256':cp['tar_sha256'],
            'inventory_sha256':cp['inventory_sha256'],'recorded_verified_files':cp['file_count'],
            'recorded_modules':cp['module_count'],'recorded_uncompressed_bytes':cp['uncompressed_bytes'],
            'producer_job_log_sha256':sha(log.encode()),
            'scope':'Authenticated hosted transport records and independent provider/log pins checked; the original checkpoint payload was not re-extracted by this reviewer. Whole producer run remains failure. Every owned root is checked fresh below.'}

script_sha = sha(Path(__file__).read_bytes())
input_sha = sha(INPUT.read_bytes())
remote = unique_json(INPUT.read_bytes())
require(remote['expected_source']==SOURCE and remote['expected_helper']==HELPER
        and remote['expected_run']==RUN and remote['expected_artifact_id']==ARTIFACT
        and remote['expected_archive_bytes']==ARCHIVE_BYTES and remote['expected_archive_sha256']==ARCHIVE_SHA
        and remote['expected_job_id']==JOB and remote['expected_spec_sha256']==SPEC_SHA,
        'Input packet differs from immutable accepted R9 pins')
provider = remote['provider_artifact']
run = remote['provider_run']
jobs = remote['provider_jobs']['jobs']
require(run['id']==int(RUN) and run['run_attempt']==1 and run['status']=='completed'
        and run['conclusion']=='success' and run['head_sha']==HELPER, 'Provider run not successful at exact helper')
require(remote['provider_jobs']['total_count']==len(jobs)==1, 'Incomplete provider job inventory')
require(jobs[0]['id']==JOB and jobs[0]['run_id']==int(RUN) and jobs[0]['run_attempt']==1
        and jobs[0]['head_sha']==HELPER and jobs[0]['status']=='completed'
        and jobs[0]['conclusion']=='success', 'Wrong or unsuccessful provider job')
require(provider['id']==ARTIFACT and provider['expired'] is False
        and provider['size_in_bytes']==ARCHIVE_BYTES and provider['digest']=='sha256:'+ARCHIVE_SHA
        and provider['workflow_run']['id']==int(RUN) and provider['workflow_run']['head_sha']==HELPER,
        'Provider artifact identity differs')
require(sha(remote['job_log'].encode())==LOG_SHA, 'Independent provider job log differs')
zip_path = Path(remote['evidence_zip'])
require(zip_path.stat().st_size==ARCHIVE_BYTES and sha(zip_path.read_bytes())==ARCHIVE_SHA,
        'Actual provider ZIP bytes differ')

with zipfile.ZipFile(zip_path) as z:
    infos = z.infolist()
    names = {x.filename for x in infos}
    require(len(infos)==len(names)==7448, 'Duplicate or unexpected ZIP member inventory')
    for i in infos:
        path = PurePosixPath(i.filename)
        require(not i.is_dir() and not path.is_absolute() and '\\' not in i.filename
                and all(part not in {'','..','.'} for part in i.filename.split('/'))
                and stat.S_IFMT(i.external_attr >> 16) in {0,stat.S_IFREG}
                and not (i.flag_bits & 1), 'Unsafe or nonregular ZIP member '+i.filename)
    j = lambda name: unique_json(z.read(name))
    manifest = j('manifest.json')
    require(set(manifest['files'])==names-{'manifest.json'}, 'Manifest coverage differs')
    for name,row in manifest['files'].items():
        require(set(row)=={'bytes','sha256'}, 'Unexpected manifest file fields '+name)
        b = z.read(name)
        require(len(b)==row['bytes'] and sha(b)==row['sha256'], 'Artifact member digest differs '+name)
    spec = j('helpers/expected-sources.json')
    require(sha(z.read('helpers/expected-sources.json'))==SPEC_SHA, 'Specification differs from reviewed launch pin')
    checkpoint_review = validate_checkpoint(z, spec, remote)
    cand = j('continuation-boundary-collar-acceptance-candidate.json')
    require(manifest['candidate_complete'] is True and manifest['source_commit']==SOURCE==spec['source_commit']==cand['proof_source_commit'], 'Wrong candidate source')
    require(manifest['compiler_sha256']==COMPILER==cand['compiler_sha256'], 'Wrong candidate compiler')
    require(manifest['run_id']==RUN==cand['run_id'] and manifest['run_attempt']=='1'==cand['run_attempt'], 'Wrong candidate execution')
    targets = spec['targets']
    require(len(targets)==len(set(targets))==10 and cand['targets']==targets, 'Wrong strict roots')
    require(set(spec['files'])=={m.replace('.','/')+'.lean' for m in targets}, 'Owned-file set differs')
    require(cand['owned_source_sha256']==spec['files'], 'Candidate owned hashes differ')
    require(z.read('helpers/targets.txt').decode().splitlines()==targets, 'Target scheduling order differs')
    require(spec['target_count']==10 and spec['origin_count']==9 and spec['required_public_heads']==84, 'Wrong explicit source inventory')
    require(spec['dependency_source_commit']=='32eb0c811b2ddaf3abd924318d4231ed5cc285e0' and len(spec['dependency_files'])==21, 'Wrong exact peer source inventory')
    for path,digest_value in {**spec['files'],**spec['dependency_files'],**spec['configuration_files']}.items():
        b = z.read('proof-source/'+path)
        require(sha(b)==digest_value and blob(b)==remote['proof_blobs'][path], 'Exact proof/config mismatch '+path)
    helper_paths = set()
    for name in sorted(n for n in names if n.startswith('helpers/')):
        rel = name.removeprefix('helpers/')
        path = '.github/workflows/continuation-boundary-collar-validation.yml' if rel=='workflow.yml' else '.github/scripts/continuation-boundary-collar/'+rel
        helper_paths.add(path)
        require(blob(z.read(name))==remote['helper_blobs'][path], 'Exact helper mismatch '+path)
    require(helper_paths==set(remote['helper_blobs']) and len(helper_paths)==18, 'Incomplete independent helper source inventory')
    nodes = j('current-closure.json')
    exact = j('exact-import-closure.json')
    require(set(nodes)==set(exact['modules']) and len(nodes)==9218, 'Exact source closure differs')
    require(exact['compiler_sha256']==COMPILER and exact['parser_sha256']==sha(z.read('helpers/ImportHeaders.lean')), 'Wrong import parser identity')
    for m,n in nodes.items():
        parsed = [x[0] for x in exact['modules'][m]['imports'] if x[0] in nodes]
        scheduled = [x for x in n['imports'] if x in nodes]
        require(set(parsed)==set(scheduled), 'Scheduler/import parser disagreement '+m)
    projects = {m:n for m,n in nodes.items() if n['root']==REPO}
    require(len(projects)==1107, 'Project closure count changed')
    source_directory = Path(remote['source_directory'])
    for m,n in projects.items():
        path = n['source'].removeprefix(REPO+'/')
        require(path in remote['proof_blobs'], 'Project source absent from immutable Git tree '+path)
        b = z.read('proof-source/'+path) if 'proof-source/'+path in names else (source_directory/path).read_bytes()
        require(blob(b)==remote['proof_blobs'][path] and sha(b)==exact['modules'][m]['source_sha256'], 'Project/source-parser/Git mismatch '+m)
    externals = j('ci-bootstrap/external-artifacts.json')
    provenance = j('ci-bootstrap/provenance.json')
    bootstrap_before = j('ci-bootstrap/source-config-before.json')
    require(bootstrap_before==j('ci-bootstrap/source-config-after.json'), 'External bootstrap changed source/configuration')
    require(sha(z.read('ci-bootstrap/external-artifacts.json'))==provenance['external_artifact_inventory_sha256'], 'External inventory binding differs')
    require(provenance['closure_count']==len(nodes) and provenance['all_six_external_parts'] is True, 'Incomplete external foundation')
    for command in provenance['commands']:
        require(command['exit_code']==0 and sha(z.read('ci-bootstrap/'+command['log']))==command['log_sha256'], 'Bootstrap command/log failed')
    receipts = {m:j('receipts/'+m+'.json') for m in projects}
    configs = {REPO+'/'+p:v for p,v in spec['configuration_files'].items()}
    source_hash = {m:row['source_sha256'] for m,row in exact['modules'].items()}

    def output_hashes(m):
        if m in projects:
            return receipts[m]['artifacts']
        e = externals[m]
        require(e['source_sha256']==source_hash[m], 'External source hash differs '+m)
        require(set(e['artifacts'])==PARTS, 'Incomplete external part set '+m)
        return {v['path']:v['sha256'] for v in e['artifacts'].values()}

    root_rows = []
    for m,n in projects.items():
        r = receipts[m]
        require(r['module']==m and r['exit_code']==0 and r['stable'] is True, 'Failed/unstable project receipt '+m)
        require(r['all_six_artifacts'] is True and r['compilerDistribution']['lean_binary_sha256']==COMPILER, 'Wrong project compiler/artifacts '+m)
        require(r['source_and_imports_before']==r['source_and_imports_after'], 'Changed direct inputs '+m)
        wanted = {n['source']:source_hash[m],**configs}
        for dep in n['imports']:
            if dep not in nodes:
                continue
            wanted[nodes[dep]['source']] = source_hash[dep]
            wanted.update(output_hashes(dep))
        require(r['source_and_imports_before']==wanted, 'Direct import/source/output bindings differ '+m)
        outstem = n['output'].removesuffix('.olean')
        require(set(r['artifacts'])=={outstem+s for s in PARTS}, 'Wrong output set '+m)
        require(sha(z.read('logs/'+m+'.log'))==r['log_sha256'], 'Compiler log mismatch '+m)
        require(r['cwd']==REPO and r['packageOptions']==[] and r['packageConfiguration']=={}, 'Wrong project options/cwd '+m)
        cmd = r['command']
        require(cmd[:2]==[LEAN,'-j1'] and re.fullmatch(r'-M(?:4096|6144|10000)',cmd[2]), 'Unsupported project compiler recipe '+m)
        expected_cmd = cmd[:3]+(['-DwarningAsError=true'] if r['warningAsError'] else [])+['-o',n['output'],'-i',outstem+'.ilean',n['source']]
        require(cmd==expected_cmd, 'Unexpected compiler command '+m)
        if m in targets:
            require(cmd[2]=='-M10000' and r['warningAsError'] is True, 'Root did not compile strictly '+m)
            require(sha(z.read('receipts/'+m+'.json'))==cand['target_receipts'][m], 'Root receipt/candidate mismatch '+m)
            ci = r['ciExecution']
            require(ci['GITHUB_RUN_ID']==RUN and ci['GITHUB_RUN_ATTEMPT']=='1', 'Root is not fresh in provider run '+m)
            require(cand['started_unix']<=ci['started_unix_time']<=ci['finished_unix_time']<=cand['finished_unix'], 'Root timing lies outside strict invocation '+m)
            for path,digest_value in r['artifacts'].items():
                rel = path.removeprefix(REPO+'/.lake/build/lib/lean/')
                require(sha(z.read('target-artifacts/'+rel))==digest_value, 'Actual target output bytes differ '+m)
            root_rows.append({'module':m,'recipe':cmd,'seconds':r['seconds'],'receipt_sha256':cand['target_receipts'][m]})
    math_options = ['-Dpp.unicode.fun=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3','-Dweak.linter.unreachableTactic=false','-Dweak.linter.unnecessarySeqFocus=false','-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.style.header=true','-Dweak.linter.checkInitImports=true','-Dweak.linter.allScriptsDocumented=true','-Dweak.linter.style.longFile=1500']
    tau_options = ['-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.unusedVariables.analyzeTactics=true','-Dweak.linter.style.longFile=1500','-Dweak.linter.style.longFileDefValue=1500','-Dweak.linter.style.header=true','-DwarningAsError=true']
    memo, visiting = {}, set()

    def digest(m):
        if m in memo:
            return memo[m]
        require(m not in visiting, 'Import cycle')
        visiting.add(m)
        if m not in nodes:
            payload = {'builtin':m,'compiler':COMPILER}
        else:
            n = nodes[m]
            root = n['root']
            pkg = root.rsplit('/',1)[-1]
            pc = {} if root==REPO else {root+'/'+f:bootstrap_before[root+'/'+f] for f in ['lakefile.lean','lakefile.toml','lean-toolchain','lake-manifest.json'] if root+'/'+f in bootstrap_before}
            opts = math_options if pkg=='mathlib' and m.split('.')[0] in {'Mathlib','Archive','Counterexamples'} else tau_options if pkg=='TauCeti' and m.startswith('TauCeti.') else []
            payload = {'module':m,'source':n['source'],'source_sha256':source_hash[m],'configuration':configs,'packageConfiguration':pc,'packageOptions':opts,'compiler':COMPILER,'imports':[[d,digest(d)] for d in n['imports']]}
        memo[m] = sha(json.dumps(payload,sort_keys=True,separators=(',',':')).encode())
        visiting.remove(m)
        return memo[m]

    policy = j('transitive-source-replay-policy.json')
    seeds = set(policy['seeds'])
    affected = {}

    def is_affected(m):
        if m not in nodes:
            return False
        if m not in affected:
            affected[m] = m in seeds or any(is_affected(d) for d in nodes[m]['imports'])
        return affected[m]

    actual_affected = {m for m in nodes if is_affected(m)}
    replay = cand['source_replay_validation']
    require(actual_affected=={r['module'] for r in replay['validated']} and len(actual_affected)==25, 'Changed-source descendant coverage differs')
    require(replay['policy_sha256']==sha(z.read('transitive-source-replay-policy.json')), 'Replay policy hash differs')
    for m in actual_affected:
        sr = receipts[m]['sourceReplay']
        require(sr['kind']=='fresh-compiler' and sr['before']==sr['after'] and sr['after']['sha256']==digest(m), 'Recursive source certificate differs '+m)
        require(sr['strictInvocation']==(m in targets), 'Replay strict root classification differs '+m)
    a = spec['audits'][0]
    expected = a['required_heads']
    records, summaries, totals = [], {}, []
    audit_log = z.read('logs/'+a['audit_module']+'.log').decode()
    for line in audit_log.splitlines():
        for field,target in [('audit_record_prefix',records),('audit_origin_prefix',None),('audit_total_prefix',totals)]:
            marker = a[field]+' '
            if marker in line:
                row = unique_json(line.split(marker,1)[1])
                if target is None:
                    require(row['module'] not in summaries, 'Duplicate audit origin')
                    summaries[row['module']] = row
                else:
                    target.append(row)
                break
    require(len(records)>=84 and len({r['name'] for r in records})==len(records) and len(summaries)==9 and len(totals)==1, 'Incomplete actual-origin audit')
    allowed = {'Classical.choice','Quot.sound','propext'}
    for r in records:
        require(set(r)=={'name','module','kind','private','required_public','axioms'}, 'Unexpected actual-origin declaration fields')
        require(all(type(r[k]) is str and r[k] for k in ('name','module','kind'))
                and type(r['private']) is bool and type(r['required_public']) is bool
                and type(r['axioms']) is list and all(type(ax) is str for ax in r['axioms'])
                and len(set(r['axioms']))==len(r['axioms']), 'Invalid declaration record types')
        require(set(r['axioms'])<=allowed, 'Unexpected recursive axiom '+r['name'])
        require(r['module'] in expected and r['required_public']==(r['name'] in expected[r['module']]), 'Wrong audited public owner')
        require(not r['required_public'] or not r['private'], 'Private required public head')
        require(not r['required_public'] or r['kind']==expected[r['module']][r['name']], 'Wrong emitted required declaration kind '+r['name'])
    required = {(owner,name,kind) for owner,heads in expected.items() for name,kind in heads.items()}
    require(len(required)==84, 'Required public audit coverage differs')
    private_count = sum(r['private'] for r in records)
    kind_counts = collections.Counter(kind for _,_,kind in required)
    require(kind_counts=={'theorem':69,'definition':15}, 'Required declaration kinds differ')
    audit_source = z.read('proof-source/'+a['audit_module'].replace('.','/')+'.lean').decode()
    audit_checks = ['let constantKind : ConstantInfo → String := fun',
        '| .axiomInfo _ => "axiom"','| .defnInfo _ => "definition"','| .thmInfo _ => "theorem"',
        '| .opaqueInfo _ => "opaque"','| .quotInfo _ => "quotient"','| .inductInfo _ => "inductive"',
        '| .ctorInfo _ => "constructor"','| .recInfo _ => "recursor"',
        'for (name, expectedKind) in required do','let actualKind := constantKind info',
        'unless actualKind == expectedKind do','fullEnv.constants.fold','collectAxioms name',
        'getModuleIdxFor?','publicEnv.contains name']
    require(all(t in audit_source for t in audit_checks), 'Missing exhaustive/kernel-kind audit checks')
    for owner,name,kind in required:
        require(f'(`{name}, "{kind}")' in audit_source, 'Required kind absent from exact audit source')
        require(any(r['module']==owner and r['name']==name and r['required_public'] for r in records), 'Required audited head absent')
    for owner,heads in expected.items():
        rows = [r for r in records if r['module']==owner]
        require(summaries[owner]=={'module':owner,'declarations':len(rows),'private':sum(r['private'] for r in rows),'required_public':len(heads)}, 'Origin summary mismatch '+owner)
    total = dict(totals[0])
    total['distinct_axioms'] = sorted(total['distinct_axioms'])
    require(total=={'origins':9,'declarations':len(records),'private':private_count,'required_public':84,'distinct_axioms':sorted({ax for r in records for ax in r['axioms']})}, 'Full audit total mismatch')
    require(cand['audit_summary_sha256']==sha(z.read('audit-summary.json')), 'Audit summary binding differs')
    require(cand['actual_origin_audit']==j('audit-summary.json'), 'Audit summary/candidate differs')
    workflow_sha = j('ci-prepare.json')['workflow_sha']
    require(workflow_sha in remote['job_log'] and HELPER in remote['job_log'] and SOURCE in remote['job_log'], 'Provider log does not bind source/helper/workflow')
    require(provider['digest'].removeprefix('sha256:') in remote['job_log'], 'Provider job log does not bind evidence upload digest')
    original_bytes = (BASE/'collar-executable-review.json').read_bytes()
    require(sha(original_bytes)==HISTORICAL_REPORT, 'Historical accepted report bytes changed')
    original = unique_json(original_bytes)
    observed = {'source_commit':SOURCE,'helper_commit':HELPER,'run_id':RUN,'run_attempt':1,
        'artifact_id':ARTIFACT,'artifact_sha256':ARCHIVE_SHA,'artifact_entries_verified':len(infos)-1,
        'project_sources_and_receipts_verified':len(projects),'source_closure_modules':len(nodes),
        'replayed_changed_descendants':len(actual_affected),'fresh_strict_roots':len(root_rows),
        'target_output_parts_verified':6*len(root_rows),'audit_origins':9,'audit_declarations':len(records),
        'audit_private_declarations':private_count,'audit_public_heads':84,'audit_kinds':dict(kind_counts),
        'allowed_recursive_axioms':sorted(allowed),'provider_job_id':JOB,
        'provider_job_log_sha256':sha(remote['job_log'].encode()),'target_receipts':root_rows,
        'checkpoint_foundation':checkpoint_review}
    require(all(original[k]==v for k,v in observed.items()), 'Recovered verification differs from historical accepted observations')
    require(sha(Path(__file__).read_bytes())==script_sha and sha(INPUT.read_bytes())==input_sha,
            'Recovery checker or input changed during execution')
    result = {'schema':'boundary-collar-recovered-independent-review/v2',
        'verdict':'PASS: independent artifact-only re-verification with the separately reviewed recovered checker',
        'checker_sha256':script_sha,'inputs_sha256':input_sha,
        'historical_checker_sha256':HISTORICAL_CHECKER,'historical_report_sha256':HISTORICAL_REPORT,
        'historical_observations_reproduced':True,'observed':observed,
        'limitations':original['limitations']+[
            'The original checker source was lost in an executor reset. This recovered checker has a different identity and does not claim byte equality with it.',
            'This execution verifies evidence and source identities only. It does not rerun Lean, adopt a binary checkpoint, or promote any action status.',
            'Upstream source/evidence/paper publication has since completed, while the original finite-K-face mathematical contract remains Open; the owned action status must respect that scope boundary.']}
    (BASE/'recovered-executable-review.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='observed'},indent=2))
    print(json.dumps({k:v for k,v in observed.items() if k not in {'target_receipts','checkpoint_foundation'}},indent=2))
