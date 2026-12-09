#!/usr/bin/env python3
"""Authenticate the pinned diagnostic artifact for expectation recovery only."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import stat
import zipfile

BASE = Path(__file__).resolve().parent
ZIP = BASE / 'focused-47899200904.zip'
OUT = BASE / 'prior-run-47899200904'
PIN = {
    'artifact_id': 16095974152,
    'bytes': 35870409,
    'sha256': 'd17b6962e9a04e2f029dbf8e347546a45fbc13573a611f4dd83eab4cf08a36c8',
    'manifest_sha256': '3857998dee284699d6bf2c2b8dbe1dad4a5f0b72322fa3e82c15889fedad41d7',
    'inventory_sha256': '1d992e0aa61e767851dd9cdeb3d726d24532e57e84f7a9925f7d8f5594c69a8b',
    'run_id': 47899200904,
    'attempt': 1,
    'helper_sha': '2d30d66d799dbcad3a1444e1e95405029db9b2f5',
    'source_sha': 'c9b8fdb0a48e5c48e7501fd3ae01e8916fbed664',
    'executed_merge_sha': '8736dccc8bd808a6441225c12890503d9e020dd3',
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(cond, message):
    if not cond:
        raise RuntimeError(message)

def main():
    run = json.loads((BASE/'run.json').read_bytes())
    providers = json.loads((BASE/'artifacts.json').read_bytes())['artifacts']
    provider = [p for p in providers if p['id'] == PIN['artifact_id']]
    require(len(provider) == 1, 'Unique expected artifact provider')
    provider = provider[0]
    require(run['id'] == PIN['run_id'] and run['run_attempt'] == PIN['attempt'], 'Run identity')
    require(run['repository']['full_name'] == 'gexahedron/unit-vector-flows-lean', 'Repository')
    require(run['repository']['id'] == 1477884363, 'Repository id')
    require(run['head_sha'] == PIN['helper_sha'], 'Helper head')
    require(run['status'] == 'completed' and run['conclusion'] == 'failure', 'Diagnostic run only')
    require(run['event'] == 'pull_request', 'Expected pull request event')
    require(run['path'] == '.github/workflows/relative-readout-focused-validation-002968.yml', 'Workflow path')
    require(provider['size_in_bytes'] == PIN['bytes'], 'Provider byte size')
    require(provider['digest'] == 'sha256:' + PIN['sha256'], 'Provider SHA256')
    require(provider['name'] == 'relative-readout-focused-evidence-002968-47899200904-1', 'Artifact name')
    require(provider['expired'] is False, 'Unexpired provider')
    require(provider['workflow_run']['id'] == PIN['run_id'], 'Provider run')
    require(provider['workflow_run']['head_sha'] == PIN['helper_sha'], 'Provider helper')
    require(provider['workflow_run']['repository_id'] == 1477884363, 'Provider repository')
    require(provider['workflow_run']['head_repository_id'] == 1477884363, 'Provider head repository')
    require(ZIP.stat().st_size == PIN['bytes'], 'Downloaded bytes')
    require(sha(ZIP.read_bytes()) == PIN['sha256'], 'Downloaded outer hash')
    with zipfile.ZipFile(ZIP) as z:
        members = z.infolist()
        names = [i.filename for i in members]
        require(len(names) == len(set(names)), 'No duplicate ZIP members')
        for i in members:
            p = PurePosixPath(i.filename)
            require(not p.is_absolute() and '..' not in p.parts and str(p) == i.filename,
                    'Canonical safe archive path: ' + i.filename)
            require('\\' not in i.filename, 'No backslash archive paths')
            require(not i.is_dir(), 'File-only ZIP members')
            require(not stat.S_ISLNK(i.external_attr >> 16), 'No symbolic links')
            require(not (i.flag_bits & 1), 'No encrypted ZIP members')
        raw_manifest = z.read('manifest.json')
        require(sha(raw_manifest) == PIN['manifest_sha256'], 'Previously authenticated raw manifest')
        manifest = json.loads(raw_manifest)
        require(set(names) == set(manifest['files']) | {'manifest.json'}, 'Exhaustive archive membership')
        require(manifest['source_commit'] == PIN['source_sha'], 'Manifest proof source')
        require(str(manifest['run_id']) == str(PIN['run_id']), 'Manifest run')
        require(str(manifest['run_attempt']) == str(PIN['attempt']), 'Manifest attempt')
        require(manifest['workflow_commit'] == PIN['executed_merge_sha'], 'Executed workflow merge')
        require(manifest['candidate_complete'] is False, 'Failure cannot supply acceptance')
        OUT.mkdir(parents=True, exist_ok=True)
        total = 0
        for name, meta in manifest['files'].items():
            data = z.read(name)
            require(len(data) == meta['bytes'], 'File byte size: ' + name)
            require(sha(data) == meta['sha256'], 'File hash: ' + name)
            dest = OUT / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            total += len(data)
        (OUT/'manifest.json').write_bytes(raw_manifest)
    require(sha((OUT/'original-checkpoint/inventory.json').read_bytes()) == PIN['inventory_sha256'],
            'Previously authenticated original inventory')
    report = {
        'schema': 'independent-expectation-recovery-authentication/v1',
        'purpose': 'Diagnostic artifact recovery only; not final proof acceptance.',
        'pins': PIN,
        'verified_manifest_files': len(manifest['files']),
        'verified_payload_bytes': total,
        'archive_members': len(names),
        'provider_observations': provider,
        'run_observation_sha256': sha((BASE/'run.json').read_bytes()),
        'provider_observation_sha256': sha((BASE/'artifacts.json').read_bytes()),
        'output': str(OUT),
    }
    (BASE/'archive-authentication.json').write_text(json.dumps(report, sort_keys=True, indent=2)+'\n')
    print(json.dumps({k: report[k] for k in ['verified_manifest_files', 'verified_payload_bytes', 'archive_members', 'output']}))

if __name__ == '__main__':
    main()
