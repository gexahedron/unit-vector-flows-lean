#!/usr/bin/env python3
"""Import only a pinned, independently exported project checkpoint.

Transport is separate from proof acceptance. The unchanged Lean builder must
validate every inherited source/import/output receipt before using it.
"""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import tarfile
import urllib.request

from ci_common import BASE, BUILD, SPEC, guard, require, sha, write_json


def get_json(relative):
    token = os.environ.get('JAIN_READ_TOKEN')
    require(bool(token), 'Read-only Actions token required for provider metadata')
    request = urllib.request.Request(
        'https://api.github.com/repos/gexahedron/unit-vector-flows-lean/' + relative,
        headers={'Authorization': 'Bearer ' + token,
                 'Accept': 'application/vnd.github+json',
                 'X-GitHub-Api-Version': '2022-11-28'})
    with urllib.request.urlopen(request, timeout=60) as response:
        return json.load(response)


def allowed(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and '..' not in path.parts
            and path.as_posix() == name, 'Noncanonical archive name')
    if name == 'build/ci-cache-pin.json':
        return True
    if name.startswith('build/receipts/'):
        return name.endswith(('.json', '.log'))
    if name.startswith('build/logs/'):
        return name.endswith('.log')
    prefix = 'unit-vector-flows-lean/.lake/build/lib/lean/'
    if name.startswith(prefix):
        module = name[len(prefix):]
        return (module.startswith('JainFirst/') or module.startswith('JainFirst.')) and module.endswith(
            ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig'))
    return False


def regular_destination(relative):
    require(allowed(relative), 'Unexpected checkpoint file: ' + relative)
    path = BASE / relative
    require(path.resolve(strict=False).is_relative_to(BASE.resolve(strict=True)),
            'Destination resolves outside disposable workspace')
    for parent in path.parents:
        if parent == BASE.parent:
            break
        require(not parent.is_symlink(), 'Checkpoint destination has a linked parent')
    require(not path.exists() and not path.is_symlink(), 'Checkpoint would overwrite an existing file')
    return path


def main():
    guard()
    require(SPEC['restore_kind'] == 'artifact', 'This transport requires artifact mode')
    pin = SPEC['artifact']
    required = {'artifact_id', 'artifact_name', 'artifact_digest', 'export_run_id',
                'export_run_attempt', 'export_workflow_commit', 'export_workflow_sha',
                'export_head_sha', 'export_base_sha', 'exporter_sha256',
                'inventory_sha256', 'archive_sha256', 'archive_bytes', 'uncompressed_bytes'}
    require(set(pin) == required, 'Checkpoint artifact is not completely pinned')
    provider = get_json('actions/artifacts/' + str(pin['artifact_id']))
    require(provider['id'] == pin['artifact_id'] and provider['name'] == pin['artifact_name']
            and provider['digest'] == pin['artifact_digest'] and not provider['expired'],
            'Provider artifact identity differs')
    require(provider['workflow_run']['id'] == pin['export_run_id']
            and provider['workflow_run']['head_sha'] == pin['export_head_sha'],
            'Provider artifact belongs to another export run/head')
    run = get_json('actions/runs/' + str(pin['export_run_id']))
    require(run['status'] == 'completed' and run['conclusion'] == 'success'
            and run['run_attempt'] == pin['export_run_attempt'] and run['event'] == 'pull_request'
            and run['path'] == '.github/workflows/jain-checkpoint-export-b7639.yml'
            and run['head_branch'] == 'codex/trine-compact-escape-verification-20261206-ecb52'
            and run['head_sha'] == pin['export_head_sha']
            and any(p['number'] == 25 for p in run['pull_requests']),
            'Provider run is not the successful owning-PR checkpoint export')
    downloaded = Path(os.environ['JAIN_CHECKPOINT_DOWNLOAD']).resolve(strict=True)
    require({p.name for p in downloaded.iterdir()} ==
            {'project-checkpoint.tar.gz', 'inventory.json', 'archive.json'},
            'Unexpected downloaded checkpoint members')
    archive = downloaded / 'project-checkpoint.tar.gz'
    inventory_file = downloaded / 'inventory.json'
    for path in [archive, inventory_file, downloaded / 'archive.json']:
        require(path.is_file() and not path.is_symlink(), 'Checkpoint download has a link or missing file')
    require(archive.stat().st_size == pin['archive_bytes'] and sha(archive) == pin['archive_sha256']
            and sha(inventory_file) == pin['inventory_sha256'], 'Checkpoint content hashes differ')
    inventory = json.loads(inventory_file.read_text())
    require(inventory['schema'] == 'jain-transferable-project-checkpoint/v1'
            and inventory['repository'] == 'gexahedron/unit-vector-flows-lean'
            and inventory['logical_base'] == str(BASE)
            and inventory['restored_cache_key'] == SPEC['restore_cache_key']
            and inventory['producer_marker'] == SPEC['restore_marker'], 'Checkpoint producer binding differs')
    expected_export = {
        'run_id': str(pin['export_run_id']), 'run_attempt': str(pin['export_run_attempt']),
        'workflow_commit': pin['export_workflow_commit'], 'workflow_sha': pin['export_workflow_sha'],
        'ref': 'refs/pull/25/merge', 'head_sha': pin['export_head_sha'],
        'base_sha': pin['export_base_sha'], 'exporter_sha256': pin['exporter_sha256'],
    }
    require(inventory['export'] == expected_export, 'Checkpoint export identity differs')
    files = inventory['files']
    require(isinstance(files, dict) and 1 <= len(files) <= 30000
            and all(allowed(name) for name in files), 'Invalid checkpoint file set')
    total = sum(row['bytes'] for row in files.values())
    require(all(type(row['bytes']) is int and row['bytes'] >= 0 for row in files.values())
            and total == pin['uncompressed_bytes'] == inventory['uncompressed_bytes']
            and total < 4_000_000_000, 'Checkpoint byte budget differs')
    staging = BUILD / 'checkpoint-import-staging'
    require(not staging.exists(), 'Refusing to overwrite an earlier checkpoint import')
    staging.mkdir()
    seen = set()
    with tarfile.open(archive, 'r:gz') as tar:
        for member in tar:
            require(member.isfile() and member.name not in seen, 'Archive link/type/duplicate rejected')
            seen.add(member.name)
            source = tar.extractfile(member)
            require(source is not None, 'Archive member has no byte stream')
            if member.name == 'inventory.json':
                require(member.size == inventory_file.stat().st_size
                        and source.read() == inventory_file.read_bytes(), 'Embedded inventory differs')
                continue
            require(member.name in files, 'Unlisted archive member')
            row = files[member.name]
            require(member.size == row['bytes'], 'Archive member size differs')
            regular_destination(member.name)
            path = staging / member.name
            path.parent.mkdir(parents=True, exist_ok=True)
            digest = hashlib.sha256()
            with path.open('xb') as destination:
                for data in iter(lambda: source.read(1024 * 1024), b''):
                    destination.write(data)
                    digest.update(data)
            require(path.stat().st_size == row['bytes'] and digest.hexdigest() == row['sha256'],
                    'Archive member hash differs')
    require(seen == set(files) | {'inventory.json'}, 'Archive inventory is incomplete')
    require(json.loads((staging / 'build/ci-cache-pin.json').read_text()) == SPEC['restore_marker'],
            'Restored cache marker differs')
    for relative in files:
        destination = regular_destination(relative)
        destination.parent.mkdir(parents=True, exist_ok=True)
        os.replace(staging / relative, destination)
    shutil.rmtree(staging)
    write_json(BUILD / 'restored-checkpoint.json', {
        'schema': 'jain-project-checkpoint-consumer/v1', 'artifact_pin': pin,
        'provider_artifact': provider, 'provider_run': run, 'files': len(files),
        'modules': len(inventory['accepted_modules']), 'bytes': total,
        'scope': 'Transport verified only. Inherited source/configuration/import/output receipt validation and fresh strict owned-root compilation remain mandatory.',
    })
    guard()
    print(json.dumps({'checkpoint_modules': len(inventory['accepted_modules']), 'files': len(files)}))


if __name__ == '__main__':
    main()
