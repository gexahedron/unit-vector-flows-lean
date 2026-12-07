"""Bind the warm dependency transport to the qualified successful ordinary37 job."""
import hashlib
import json
import re
import subprocess

from ci_common import SPEC, BUILD, guard, require, write_json

PREFIX = 'repos/gexahedron/unit-vector-flows-lean/'


def api(path):
    return json.loads(subprocess.check_output(['gh', 'api', PREFIX + path]))


def qualify():
    guard()
    pin, transfer = SPEC['checkpoint_qualification'], SPEC['checkpoint']
    require(SPEC['restore_mode'] == 'qualified-ordinary37-artifact', 'No legacy/cache fallback is allowed')
    run = api(f"actions/runs/{pin['run_id']}/attempts/{pin['run_attempt']}")
    require(run['id'] == transfer['run_id'] == pin['run_id'] == 47831765399 and
            run['run_attempt'] == pin['run_attempt'] == 1 and
            run['head_sha'] == transfer['head_sha'] == pin['head_sha'] and
            run['path'] == pin['workflow_path'] and run['head_branch'] == pin['head_branch'] and
            run['event'] == 'pull_request' and run['status'] == 'completed' and run['conclusion'] == 'success',
            'The successful ordinary37 run/attempt identity differs')
    jobs = api(f"actions/runs/{pin['run_id']}/attempts/{pin['run_attempt']}/jobs?per_page=100")
    require(jobs['total_count'] == len(jobs['jobs']), 'Producer job list is truncated')
    chosen = [j for j in jobs['jobs'] if j['id'] == pin['job_id']]
    require(len(chosen) == 1, 'The exact qualified ordinary37 job is missing')
    job = chosen[0]
    require(job['run_id'] == pin['run_id'] and job['run_attempt'] == pin['run_attempt'] and
            job['head_sha'] == pin['head_sha'] and job['name'] == pin['job_name'] and
            job['status'] == 'completed' and job['conclusion'] == 'success', 'Producer job identity differs')
    for name in pin['required_successful_steps']:
        steps = [s for s in job['steps'] if s['name'] == name]
        require(len(steps) == 1 and steps[0]['status'] == 'completed' and steps[0]['conclusion'] == 'success',
                'A strict/audit/export step did not succeed: ' + name)
    head = api('git/commits/' + pin['head_sha'])
    merge = api('git/commits/' + pin['workflow_commit'])
    require(head['sha'] == pin['head_sha'] and head['tree']['sha'] == pin['head_tree'] and
            [p['sha'] for p in head['parents']] == pin['head_parents'], 'Qualified helper source ancestry differs')
    require(merge['sha'] == pin['workflow_commit'] and [p['sha'] for p in merge['parents']] ==
            [pin['workflow_base_parent'], pin['head_sha']], 'Executed producer merge differs')
    trees = {}
    def blob_at(tree, path):
        parts = path.split('/')
        for index, part in enumerate(parts):
            if tree not in trees:
                trees[tree] = api('git/trees/' + tree)
            data = trees[tree]
            require(data.get('truncated') is False, 'Git tree is truncated')
            found = [e for e in data['tree'] if e['path'] == part]
            require(len(found) == 1, 'Qualified producer path is missing or ambiguous')
            entry = found[0]
            if index == len(parts) - 1:
                require(entry['type'] == 'blob' and entry['mode'] == '100644', 'Producer source is not a regular blob')
                return entry['sha']
            require(entry['type'] == 'tree', 'Producer path traverses a non-directory')
            tree = entry['sha']
    for commit in (head, merge):
        for path, blob in pin['code_blobs'].items():
            require(blob_at(commit['tree']['sha'], path) == blob, 'Executed producer code differs: ' + path)
    # Capture remote control-sequence bytes directly; never render them in a terminal.
    encoded = subprocess.check_output(['gh', 'api', '--allow-escape-sequences',
                                       PREFIX + f"actions/jobs/{pin['job_id']}/logs"])
    log = encoded.decode('utf-8')
    require(encoded == log.encode('utf-8') and len(encoded) == pin['decoded_job_log_utf8_bytes'] and
            hashlib.sha256(encoded).hexdigest() == pin['decoded_job_log_sha256'],
            'The immutable decoded producer log bytes differ')
    require(set(re.findall(r'CONSERVATION_CI_WORKFLOW_SHA:\s*([0-9a-f]{40})', log)) ==
            {pin['workflow_commit']}, 'Actual producer workflow binding differs')
    def record(marker):
        rows = []
        for line in log.splitlines():
            if marker in line:
                try:
                    rows.append(json.loads(line.split(marker, 1)[1]))
                except json.JSONDecodeError:
                    pass
        require(len(rows) == 1, 'Producer diagnostic is missing or duplicated: ' + marker)
        return rows[0]
    archive = record('ORDINARY_INJECTIVITY_CHECKPOINT_ARCHIVE ')
    require(archive == {
        'schema': 'jain-project-checkpoint-archive/v1', 'archive_bytes': transfer['tar_bytes'],
        'archive_sha256': transfer['tar_sha256'], 'inventory_sha256': transfer['inventory_sha256'],
        'files': transfer['file_count'], 'modules': transfer['module_count'],
        'uncompressed_bytes': transfer['uncompressed_bytes'], 'export_run_id': str(pin['run_id']),
        'restored_cache_key': SPEC['restore_cache_key'], 'producer_marker': SPEC['restore_marker']},
        'Observed current-epoch inner transport inventory differs')
    require(record('ORDINARY_INJECTIVITY_CHECKPOINT_MARKER ') == SPEC['restore_marker'],
            'Observed producer marker differs')
    provider = api(f"actions/artifacts/{transfer['artifact_id']}")
    require(provider['id'] == transfer['artifact_id'] and provider['name'] == pin['artifact_name'] and
            provider['expired'] is False and provider['size_in_bytes'] == transfer['archive_bytes'] and
            provider['digest'] == 'sha256:' + transfer['archive_sha256'] and
            provider['workflow_run']['id'] == pin['run_id'] and
            provider['workflow_run']['head_sha'] == pin['head_sha'], 'Provider ZIP identity differs')
    write_json(BUILD / 'transport-qualification.json', {
        'schema': 'coherent-collar-qualified-ordinary37-provider/v1', 'pin': pin,
        'run': run, 'job': job, 'provider': provider, 'archive': archive,
        'decoded_job_log_sha256': hashlib.sha256(encoded).hexdigest(),
        'scope': 'Producer/provider qualification only. Physical ZIP/tar/inventory/per-file checks and current source/import/output guards remain mandatory.'})
    guard()
    print('Qualified immutable successful ordinary37 provider; physical transport and fresh eight-root collar validation remain mandatory.')


if __name__ == '__main__':
    qualify()
