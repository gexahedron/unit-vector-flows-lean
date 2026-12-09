#!/usr/bin/env python3
"""Explicitly pinned portable cache import for manual main Lean CI runs.

This does not extend ci.py fetch's producer trust. It downloads data only after
all pins and the consumer/producer identities pass, then delegates the complete
ABI, inventory and member checks to the unchanged common restore command.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('reviewed_resume_common_ci', HERE / 'ci.py')
ci = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(ci)
REPOSITORY = 'gexahedron/unit-vector-flows-lean'
REPOSITORY_ID = 1477884363
PREFIX = 'REVIEWED_CHECKPOINT_'


@dataclass(frozen=True)
class Pins:
    run: int
    attempt: int
    source: str
    workflow: str
    sha256: str


def read_pins(env) -> Pins | None:
    values = {name: env.get(PREFIX + name.upper(), '')
              for name in ('run', 'attempt', 'source', 'workflow', 'sha256')}
    if not values['run']:
        if any(values[name] for name in ('source', 'workflow', 'sha256')):
            raise ValueError('A reviewed checkpoint requires all five pins, including its run ID')
        return None
    if any(not re.fullmatch(r'[1-9][0-9]{0,19}', values[name]) for name in ('run', 'attempt')):
        raise ValueError('Checkpoint run and attempt must be positive decimal integers')
    if not re.fullmatch(r'[0-9a-f]{40}', values['source']):
        raise ValueError('Checkpoint source must be its exact lowercase 40-hex commit')
    if not re.fullmatch(r'\.github/workflows/[A-Za-z0-9][A-Za-z0-9_.-]*\.ya?ml', values['workflow']):
        raise ValueError('Checkpoint workflow must be one canonical workflow file path')
    if not re.fullmatch(r'[0-9a-f]{64}', values['sha256']):
        raise ValueError('Checkpoint SHA256 must explicitly pin checkpoint.tar.gz')
    return Pins(int(values['run']), int(values['attempt']), values['source'],
                values['workflow'], values['sha256'])


def require_manual_main(env) -> None:
    expected = {'GITHUB_REPOSITORY': REPOSITORY, 'GITHUB_EVENT_NAME': 'workflow_dispatch',
                'GITHUB_REF': 'refs/heads/main',
                'GITHUB_WORKFLOW_REF': REPOSITORY + '/.github/workflows/lean-ci.yml@refs/heads/main'}
    if any(env.get(name) != value for name, value in expected.items()):
        raise ValueError('Reviewed checkpoint import is restricted to manual Lean CI on main')


def validate_run(run, pins: Pins) -> None:
    expected = {'id': pins.run, 'run_attempt': pins.attempt,
                'path': pins.workflow, 'status': 'completed'}
    if any(run.get(name) != value for name, value in expected.items()):
        raise ValueError('Checkpoint producer does not match the reviewed run/attempt/source/workflow')
    if not re.fullmatch(r'[0-9a-f]{40}', run.get('head_sha', '')):
        raise ValueError('Checkpoint producer lacks an exact API head commit')
    if run['head_sha'] != pins.source and run.get('event') != 'pull_request':
        raise ValueError('Non-PR source differs from the reviewed checkout')
    if run.get('event') not in ('push', 'workflow_dispatch', 'pull_request'):
        raise ValueError('Unsupported checkpoint producer trigger')
    if run.get('conclusion') not in ('success', 'failure', 'cancelled'):
        raise ValueError('Checkpoint producer has no completed build result')
    for name in ('repository', 'head_repository'):
        if (run.get(name, {}).get('full_name') != REPOSITORY or
                run.get(name, {}).get('id') != REPOSITORY_ID):
            raise ValueError('Checkpoint producer must be from this exact repository')


def validate_pr_merge_source(commit, run, pins: Pins) -> None:
    parents = commit.get('parents', [])
    if (run['event'] != 'pull_request' or commit.get('sha') != pins.source or
            len(parents) != 2 or run['head_sha'] not in [parent.get('sha') for parent in parents]):
        raise ValueError('Reviewed checkout is not the PR merge of the authenticated API head')


def validate_artifact(listing, pins: Pins, run):
    rows = listing.get('artifacts', [])
    if listing.get('total_count') != len(rows):
        raise ValueError('Checkpoint artifact listing is incomplete')
    matches = [row for row in rows if row.get('name') == f'lean-checkpoint-{pins.attempt}']
    if len(matches) != 1:
        raise ValueError('Reviewed checkpoint artifact is missing or ambiguous')
    artifact = matches[0]
    if (artifact.get('expired') is not False or
            not isinstance(artifact.get('id'), int) or artifact['id'] <= 0 or
            not 0 < artifact.get('size_in_bytes', 0) <= 8 * 1024**3 or
            not re.fullmatch(r'sha256:[0-9a-f]{64}', artifact.get('digest', ''))):
        raise ValueError('Checkpoint artifact is expired or has invalid transport metadata')
    producer = artifact.get('workflow_run', {})
    expected = {'id': pins.run, 'head_sha': run['head_sha'],
                'repository_id': REPOSITORY_ID, 'head_repository_id': REPOSITORY_ID}
    if any(producer.get(name) != value for name, value in expected.items()):
        raise ValueError('Checkpoint artifact producer does not match the reviewed source')
    return artifact


def validate_marker(marker, pins: Pins, run, identity) -> None:
    if (marker.get('schema') != ci.SCHEMA or marker.get('identity') != identity or
            marker.get('source_commit') != pins.source or
            marker.get('acceptance') != 'cache-and-progress-only'):
        raise ValueError('Checkpoint marker source/ABI/schema does not match')
    producer = marker.get('producer', {})
    expected = {'GITHUB_REPOSITORY': REPOSITORY, 'GITHUB_RUN_ID': str(pins.run),
                'GITHUB_RUN_ATTEMPT': str(pins.attempt), 'GITHUB_EVENT_NAME': run['event']}
    if any(producer.get(name) != value for name, value in expected.items()):
        raise ValueError('Checkpoint marker producer does not match')
    if run['head_sha'] != pins.source and producer.get('GITHUB_SHA') != pins.source:
        raise ValueError('PR merge checkout differs from the producer event commit')
    for name in ('GITHUB_SHA', 'GITHUB_WORKFLOW_SHA'):
        if not re.fullmatch(r'[0-9a-f]{40}', producer.get(name, '')):
            raise ValueError('Checkpoint marker lacks an exact producer commit')
        # A PR's merge commit differs from its reviewed checkout/source head.
        if run['event'] != 'pull_request' and producer[name] != pins.source:
            raise ValueError('Non-PR checkpoint producer commit does not match its source')


def read_verified_marker(archive: Path, pins: Pins, run, identity) -> bytes:
    if archive.is_symlink() or not archive.is_file() or ci.digest(archive) != pins.sha256:
        raise ValueError('Checkpoint archive does not match the explicit reviewed SHA256')
    with tarfile.open(archive, 'r|gz') as tar:
        member = tar.next()
        if (member is None or member.name != 'checkpoint.json' or not member.isfile()
                or member.size > 64 * 1024**2):
            raise ValueError('Checkpoint must begin with its bounded regular marker')
        raw = tar.extractfile(member).read()
    validate_marker(json.loads(raw), pins, run, identity)
    return raw


def restore_reviewed(repo: Path, state: Path, pins: Pins) -> None:
    require_manual_main(os.environ)  # Reject other consumers before any network operation.
    consumer = ci.output(['git', 'rev-parse', 'HEAD'], repo)
    if consumer != os.environ.get('GITHUB_SHA'):
        raise ValueError('Manual consumer checkout differs from the dispatched main commit')
    provenance = state / 'reviewed-resume'
    provenance.mkdir(parents=True, exist_ok=False)
    request = lambda path: json.loads(ci.output(['gh', 'api', f'repos/{REPOSITORY}/{path}'], repo))
    run = request(f'actions/runs/{pins.run}/attempts/{pins.attempt}')
    validate_run(run, pins)
    ci.write_json(provenance / 'run.json', run)
    if run['head_sha'] != pins.source:
        commit = request(f'git/commits/{pins.source}')
        validate_pr_merge_source(commit, run, pins)
        ci.write_json(provenance / 'pr-merge-source.json', commit)
    listing = request(f'actions/runs/{pins.run}/artifacts?per_page=100')
    artifact = validate_artifact(listing, pins, run)
    ci.write_json(provenance / 'artifact.json', artifact)
    identity = ci.identity(repo)
    with tempfile.TemporaryDirectory(dir=state) as directory:
        download = Path(directory)
        command = ['gh', 'run', 'download', str(pins.run), '--repo', REPOSITORY,
                   '--name', f'lean-checkpoint-{pins.attempt}', '--dir', str(download)]
        with (provenance / 'download.log').open('wb') as log:
            subprocess.run(command, cwd=repo, stdout=log, stderr=subprocess.STDOUT, check=True)
        if {path.name for path in download.iterdir()} != {'checkpoint.tar.gz', 'checkpoint.sha256'}:
            raise ValueError('Unexpected files in the portable checkpoint artifact')
        for path in download.iterdir():
            if path.is_symlink() or not path.is_file():
                raise ValueError('Portable checkpoint must contain two regular files')
        archive = download / 'checkpoint.tar.gz'
        checksum = (download / 'checkpoint.sha256').read_text().split()
        if checksum != [pins.sha256, 'checkpoint.tar.gz']:
            raise ValueError('Uploaded checksum differs from the explicit reviewed pin')
        (provenance / 'checkpoint.json').write_bytes(read_verified_marker(archive, pins, run, identity))
        command = [sys.executable, str(HERE / 'ci.py'), '--repo', str(repo), '--state', str(state),
                   'restore', str(archive), '--sha256', pins.sha256]
        ci.write_json(provenance / 'restore-command.json', {'argv': command, 'cwd': str(repo)})
        with (provenance / 'restore.log').open('wb') as log:
            subprocess.run(command, cwd=repo, stdout=log, stderr=subprocess.STDOUT, check=True)
    receipt = {'schema': 'reviewed-main-checkpoint-resume/v1', 'acceptance': 'cache-and-progress-only',
               'consumer_source_commit': consumer, 'provider_source_commit': pins.source,
               'provider_run': pins.run, 'provider_attempt': pins.attempt,
               'provider_workflow': pins.workflow, 'artifact_id': artifact['id'],
               'artifact_url': f'https://github.com/{REPOSITORY}/actions/runs/{pins.run}/artifacts/{artifact["id"]}',
               'archive_sha256': pins.sha256, 'identity': identity, 'restore_exit_code': 0,
               'consumer_run': os.environ.get('GITHUB_RUN_ID'),
               'consumer_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
               'files_sha256': {path.name: ci.digest(path) for path in sorted(provenance.iterdir())}}
    ci.write_json(provenance / 'receipt.json', receipt)
    # Keep the original marker/inventory and small producer/transport records in
    # the standard cache/checkpoint too. No original archive bytes are duplicated.
    saved = ci.cache_root(state) / ci.abi_key(identity) / 'reviewed-resume'
    saved.mkdir(parents=True, exist_ok=True)
    for path in provenance.iterdir():
        shutil.copyfile(path, saved / path.name)
    print(json.dumps(receipt, sort_keys=True))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path.cwd())
    parser.add_argument('--state', type=Path)
    parser.add_argument('--check-only', action='store_true')
    args = parser.parse_args()
    pins = read_pins(os.environ)
    if pins is None:
        return
    require_manual_main(os.environ)
    if not args.check_only:
        repo = args.repo.resolve()
        restore_reviewed(repo, (args.state or repo / '.lean-ci').resolve(), pins)


if __name__ == '__main__':
    main()
