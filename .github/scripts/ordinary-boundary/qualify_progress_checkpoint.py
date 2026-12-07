"""Qualify raw per-module progress from one exact failed validation run.

The original PR42 foundation chain is qualified separately and kept verbatim.
No whole-batch acceptance follows from this progress-only transport.
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

from ci_common import BASE, BUILD, METADATA, SPEC, guard, require, sha, write_json

PREFIX = 'repos/gexahedron/unit-vector-flows-lean/'


def raw(path):
    command = ['gh', 'api']
    if path.startswith('actions/jobs/') and path.endswith('/logs'):
        command.append('--allow-escape-sequences')
    return subprocess.check_output(command + [PREFIX + path])


def api(path):
    return json.loads(raw(path))


def qualify_provider():
    guard()
    pin, transfer = SPEC['checkpoint_qualification'], SPEC['checkpoint']
    require(pin['kind'] == 'successful-per-module-progress-from-failed-owned-validation',
            'Wrong checkpoint qualification mode')
    require(pin['source_commit'] == SPEC['source_commit'] == SPEC['restore_marker']['source_commit'],
            'The partial producer source differs from the intended immutable source')
    run = api(f"actions/runs/{pin['run_id']}/attempts/{pin['run_attempt']}")
    require(run['id'] == transfer['run_id'] == pin['run_id'] and
            run['run_attempt'] == pin['run_attempt'] == 1 and
            run['head_sha'] == transfer['head_sha'] == pin['head_sha'] and
            run['path'] == pin['workflow_path'] and run['head_branch'] == pin['head_branch'] and
            run['event'] == pin['event'] == 'push' and run['status'] == 'completed' and
            run['conclusion'] == transfer['run_conclusion'] == 'failure',
            'The exact failed progress producer run/attempt differs')
    jobs = api(f"actions/runs/{pin['run_id']}/attempts/{pin['run_attempt']}/jobs?per_page=100")
    require(jobs['total_count'] == len(jobs['jobs']), 'Progress job list is truncated')
    chosen = [job for job in jobs['jobs'] if job['id'] == pin['job_id']]
    require(len(chosen) == 1, 'The exact progress producer job is missing')
    job = chosen[0]
    require(job['run_id'] == pin['run_id'] and job['run_attempt'] == pin['run_attempt'] and
            job['head_sha'] == pin['head_sha'] and job['name'] == pin['job_name'] and
            job['status'] == 'completed' and job['conclusion'] == 'failure',
            'The exact failed progress job identity differs')
    steps = [{key:step[key] for key in ('name','status','conclusion')} for step in job['steps']]
    require(steps == pin['steps'], 'Actual prepare/qualification/download/export/upload steps differ')
    failed = [step['name'] for step in steps if step['conclusion'] == 'failure']
    require(failed == ['Verify actual imports and compile all 24 roots freshly'],
            'Failure occurred outside the declared compiler validation step')
    head = api('git/commits/' + pin['head_sha'])
    require(head['sha'] == pin['head_sha'] and head['tree']['sha'] == pin['head_tree'] and
            [p['sha'] for p in head['parents']] == [pin['parent_sha']],
            'The exact executed helper source ancestry differs')
    proof = api('git/commits/' + pin['source_commit'])
    require(proof['sha'] == pin['source_commit'] and proof['tree']['sha'] == pin['source_tree'],
            'The immutable producer proof-source tree differs')
    trees = {}
    def blob_at(tree, path):
        parts = path.split('/')
        for index, part in enumerate(parts):
            if tree not in trees:
                trees[tree] = api('git/trees/' + tree)
            data = trees[tree]
            require(data.get('truncated') is False, 'Progress helper Git tree is truncated')
            found = [entry for entry in data['tree'] if entry['path'] == part]
            require(len(found) == 1, 'Pinned helper source is missing or ambiguous: ' + path)
            entry = found[0]
            if index == len(parts)-1:
                require(entry['type'] == 'blob' and entry['mode'] == '100644',
                        'Pinned helper source is not a regular Git blob')
                return entry['sha']
            require(entry['type'] == 'tree', 'Pinned helper path crosses a non-directory')
            tree = entry['sha']
    for path, wanted in pin['helper_files'].items():
        blob = blob_at(head['tree']['sha'], path)
        require(blob == wanted['git_blob'], 'Executed helper Git blob differs: ' + path)
        content = api('git/blobs/' + blob)
        require(content['sha'] == blob and content['encoding'] == 'base64', 'Invalid helper blob response')
        encoded = base64.b64decode(content['content'].replace('\n',''), validate=True)
        require(len(encoded) == content['size'] and hashlib.sha256(encoded).hexdigest() == wanted['sha256'],
                'Executed helper SHA256 differs: ' + path)
    log = raw(f"actions/jobs/{pin['job_id']}/logs").decode('utf-8')
    encoded = log.encode('utf-8')
    require(len(encoded) == pin['decoded_job_log_utf8_bytes'] and
            hashlib.sha256(encoded).hexdigest() == pin['decoded_job_log_sha256'],
            'Decoded producer job log differs from the frozen observation')
    require(set(re.findall(r'CONSERVATION_CI_WORKFLOW_SHA:\s*([0-9a-f]{40})',log)) == {pin['head_sha']},
            'Actual producer workflow revision differs')
    actual_lines = [line for line in log.splitlines() if '\x1b[36;1m' not in line]
    queues = [tuple(map(int,m.groups())) for line in actual_lines
              if (m:=re.search(r'Z Build (\d+) modules; reuse (\d+) cached modules; jobs (\d+)$',line))]
    require(queues == [(pin['queue_build'],pin['queue_reuse'],pin['queue_jobs'])],
            'Observed bounded producer queue differs')
    successes = [m.group(1) for line in actual_lines
                 if (m:=re.search(r'Z \[\d+/\d+\] (JainFirst\.[A-Za-z0-9_.]+)\s*$',line))]
    failures = [m.group(1) for line in actual_lines
                if (m:=re.search(r'Z FAILED (JainFirst\.[A-Za-z0-9_.]+)\s*$',line))]
    require(successes == pin['current_run_successful_modules'] and
            failures == [pin['validation_failure_module']] and
            any('NO_AUTOMATIC_RETRY '+pin['validation_failure_module']+':' in line for line in actual_lines) and
            not any(re.search(r'Z MEMORY_RETRY_REQUEST ',line) for line in actual_lines),
            'Observed successful progress or first-failure policy differs')
    records=[]
    for line in actual_lines:
        if pin['archive_record_marker'] in line:
            try:records.append(json.loads(line.split(pin['archive_record_marker'],1)[1]))
            except json.JSONDecodeError:pass
    require(len(records)==1, 'Progress archive record missing or duplicated')
    archive=records[0]
    require(archive['schema']=='jain-project-checkpoint-archive/v1' and
            archive['archive_bytes']==transfer['tar_bytes'] and archive['archive_sha256']==transfer['tar_sha256'] and
            archive['inventory_sha256']==transfer['inventory_sha256'] and archive['files']==transfer['file_count'] and
            archive['modules']==transfer['module_count'] and archive['uncompressed_bytes']==transfer['uncompressed_bytes'] and
            archive['export_run_id']==str(pin['run_id']) and archive['restored_cache_key']==pin['cache_key'] and
            archive['producer_marker']==SPEC['restore_marker'], 'Observed partial checkpoint transport differs')
    provider=api('actions/artifacts/'+str(transfer['artifact_id']))
    require(provider['id']==transfer['artifact_id'] and not provider['expired'] and
            provider['size_in_bytes']==transfer['archive_bytes'] and
            provider['digest']=='sha256:'+transfer['archive_sha256'] and
            provider['workflow_run']['id']==pin['run_id'] and provider['workflow_run']['head_sha']==pin['head_sha'],
            'Actual partial checkpoint provider differs')
    write_json(BUILD/'checkpoint-producer-qualification.json',{
        'schema':'ordinary-boundary-partial-progress-qualification/v1','status':'qualified-for-guarded-progress-transport',
        'producer_run':pin['run_id'],'producer_attempt':pin['run_attempt'],'producer_job':pin['job_id'],
        'producer_helper':pin['head_sha'],'producer_source':pin['source_commit'],'provider':provider,
        'decoded_job_log_utf8_sha256':pin['decoded_job_log_sha256'],'original_pr42_foundation':SPEC['original_pr42_foundation'],
        'new_proof_acceptance':False,'scope':'Progress only from an explicitly failed validation job. Physical downstream bytes and unchanged per-module recursive input/recipe/log/six-output guards remain mandatory.'})
    print('Exact failed producer and successful per-module export qualified; no full-batch proof acceptance.')


def verify_restored():
    guard()
    pin=SPEC['checkpoint_qualification']
    inventory=json.loads((METADATA/'inventory.json').read_text())
    require(inventory['schema']=='jain-transferable-project-checkpoint/v1' and
            inventory['repository']=='gexahedron/unit-vector-flows-lean' and
            inventory['logical_base']==str(BASE) and inventory['restored_cache_key']==pin['cache_key'],
            'Raw checkpoint inventory schema or logical identity differs')
    exported=inventory['export']
    exporter='.github/scripts/ordinary-boundary/export_checkpoint.py'
    require(exported['run_id']==str(pin['run_id']) and exported['run_attempt']==str(pin['run_attempt']) and
            exported['workflow_commit']==pin['head_sha'] and exported['workflow_sha']==pin['head_sha'] and
            exported['head_sha']==pin['head_sha'] and exported['ref']=='refs/heads/'+pin['head_branch'] and
            exported['exporter_sha256']==pin['helper_files'][exporter]['sha256'],
            'Raw progress inventory exporter provenance differs')
    require(inventory['producer_marker']==SPEC['restore_marker'], 'Restored progress marker was relabelled')
    accepted=inventory['accepted_modules']
    require(pin['validation_failure_module'] not in accepted, 'Failed compiler result was accepted by transport')
    require(set(pin['current_run_successful_modules'])<=set(accepted), 'Actual successful new progress missing')
    latest=[]
    for module,row in accepted.items():
        require(re.fullmatch(r'JainFirst(?:\.[A-Za-z0-9_]+)*',module) is not None,'Invalid transported module name')
        relative=PurePosixPath(row['receipt'])
        require(not relative.is_absolute() and '..' not in relative.parts and
                str(relative)=='build/receipts/'+module+'.json','Unrecognized raw receipt path')
        receipt_path=BASE/relative
        receipt=json.loads(receipt_path.read_text())
        require(receipt['module']==module and receipt['exit_code']==0 and receipt['stable'] is True and
                receipt['all_six_artifacts'] is True and receipt['source_and_imports_before']==receipt['source_and_imports_after'] and
                row['source_and_imports']==receipt['source_and_imports_after'],
                'Only successful unchanged raw receipt inputs may be transported: '+module)
        require(sha(receipt_path)==inventory['files'][str(relative)]['sha256'],'Raw receipt changed after physical restore')
        stem='unit-vector-flows-lean/.lake/build/lib/lean/'+module.replace('.','/')
        wanted={str(BASE/(stem+suffix)):inventory['files'][stem+suffix]['sha256']
                for suffix in ('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig')}
        require(receipt['artifacts']==wanted,'Raw six-output map differs from authenticated inventory: '+module)
        log='build/logs/'+module+'.log'
        require(receipt['log_sha256']==inventory['files'][log]['sha256'] and sha(BASE/log)==receipt['log_sha256'],
                'Raw successful compiler log differs: '+module)
        execution=receipt.get('ciExecution',{})
        if execution.get('GITHUB_RUN_ID')==str(pin['run_id']):
            require(execution.get('GITHUB_RUN_ATTEMPT')==str(pin['run_attempt']) and
                    execution.get('GITHUB_SHA')==pin['head_sha'] and
                    execution.get('CONSERVATION_CI_WORKFLOW_SHA')==pin['head_sha'],
                    'Progress receipt attempt/helper/workflow differs')
            latest.append(module)
    require(sorted(latest)==sorted(pin['current_run_successful_modules']), 'Unexpected latest-run successful module set')
    write_json(BUILD/'checkpoint-restored-progress.json',{
        'schema':'ordinary-boundary-restored-raw-progress/v1','successful_raw_modules':len(accepted),
        'new_successful_modules':sorted(latest),'failed_module_excluded':pin['validation_failure_module'],
        'marker_preserved':SPEC['restore_marker'],'new_proof_acceptance':False,
        'scope':'Physical transport and raw successful receipt/log/six-map checks only. The unchanged actual-import/recursive/source/config/compiler/recipe/output guards decide reuse; all37 mandatory modules are cleared and freshly checked.'})
    print('Restored raw successful module progress checked; failed module excluded; all consumer guards remain required.')


if __name__=='__main__':
    parser=argparse.ArgumentParser();mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--provider',action='store_true');mode.add_argument('--restored',action='store_true')
    args=parser.parse_args()
    if args.provider:qualify_provider()
    else:verify_restored()
