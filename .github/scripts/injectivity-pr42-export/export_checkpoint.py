#!/usr/bin/env python3
"""Read and authenticate one accepted legacy cache; export it without compiling.

The accepted independent checker is executed unchanged by the workflow. This
script prepares only detached sources and the official compiler distribution,
then binds the restored physical project bytes to the checker's full evidence.
It never invokes Lean, Lake, a build/bootstrap entrypoint, or a cache save/stamp.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import tarfile


REPOSITORY = 'gexahedron/unit-vector-flows-lean'
BRANCH = 'codex/coherent-broken-collar-verification-20261206-6f8b'
CHECKER_COMMIT = '047c185c07ad8076ae0526b41e5d76c6af664906'
SOURCE_COMMIT = '4f7368f19dd0fb0f637d6dfeeb7795edbfab1a3f'
HELPER_COMMIT = 'e68f40ffe0c4a57662312bc16f14c859d636c32b'
WORKFLOW_COMMIT = '022d96e53a117b331741ac6f57df0f36f36dd1a5'
KEY = 'coherent-broken-collar-v1-linux-x64-6f8b-run-47761472850-attempt-1'
BASE = Path('/workspace/scratch/33b22a72589c')
LIB = BASE / 'unit-vector-flows-lean/.lake/build/lib/lean'
BUILD = BASE / 'build'
BINARY_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
CHECKED_FILES = {
    'check_archive.py': '5e1c2fa47fa77b3acd74ed24326f1ff4d8672d3c5989012d7c85d32db053a02e',
    'prepare_inputs.py': 'af67809debc25bb7c5f312f07a6380368f4a412c81d7a6d4aa7de2f8462f4114',
    'pin.json': '53a8b7654595355ba0d6115f8c8e988acfc3d497754c9e1de5d11f111f2a9023',
}
MARKER = {
    'schema': 'coherent-broken-collar-exact-source-cache/v1',
    'source_commit': SOURCE_COMMIT,
    'original_baseline_source': '1cabafaff1e8a0c9833e419511dd08a774218a27',
    'compiler_sha256': BINARY_SHA,
    'run_id': '47761472850',
    'run_attempt': '1',
    'scope': 'Per-module receipt and full changed-source replay guards remain mandatory on restoration.',
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    h = hashlib.sha256()
    before = path.stat()
    with path.open('rb') as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(data)
    after = path.stat()
    require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
            'Input changed while hashing: ' + str(path))
    return h.hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def guard():
    require(os.environ.get('GITHUB_ACTIONS') == 'true' and
            os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted' and
            os.environ.get('RUNNER_OS') == 'Linux', 'Only an isolated GitHub-hosted Linux runner is allowed')
    require(os.environ.get('GITHUB_REPOSITORY') == REPOSITORY and
            os.environ.get('GITHUB_EVENT_NAME') == 'pull_request' and
            os.environ.get('GITHUB_HEAD_REF') == BRANCH and
            os.environ.get('GITHUB_BASE_REF') == 'main' and
            os.environ.get('GITHUB_REF') == 'refs/pull/42/merge', 'Unexpected repository or PR42 cache scope')
    require(re.fullmatch(r'[0-9a-f]{40}', os.environ.get('INJECTIVITY_EXPORT_WORKFLOW_SHA', '')) and
            os.environ.get('INJECTIVITY_EXPORT_WORKFLOW_REF', '').startswith(
                REPOSITORY + '/.github/workflows/injectivity-pr42-checkpoint-export.yml@refs/'),
            'The executing export workflow identity is required')
    event = read_json(Path(os.environ['GITHUB_EVENT_PATH']))
    pr = event['pull_request']
    require(event['number'] == pr['number'] == 42 and
            pr['head']['ref'] == BRANCH and pr['base']['ref'] == 'main' and
            pr['head']['repo']['full_name'] == pr['base']['repo']['full_name'] == REPOSITORY,
            'The same-repository original verification PR is required')
    workspace = Path(os.environ['GITHUB_WORKSPACE']).resolve(strict=True)
    automation = workspace / 'automation'
    head = subprocess.check_output(['git', '-C', str(automation), 'rev-parse', 'HEAD'], text=True).strip()
    require(head == pr['head']['sha'] and head != HELPER_COMMIT and re.fullmatch(r'[0-9a-f]{40}', head),
            'The exact export-only event head must be checked out')
    require(Path(__file__).resolve().is_relative_to(automation), 'Export script is outside the event checkout')
    old_workflow = automation / '.github/workflows/coherent-broken-collar-validation.yml'
    require(sha(old_workflow) == 'e28668827de424e1ffd259ed85ad7daaa3e4f4b1f2ca61c5337a3b375002b6ac',
            'Original proof validation must be disabled at this export-only head')
    checker = workspace / 'checker'
    require(subprocess.check_output(['git', '-C', str(checker), 'rev-parse', 'HEAD'], text=True).strip() == CHECKER_COMMIT,
            'Independent checker checkout differs from the accepted commit')
    scripts = checker / 'review/coherent-broken-collar-checker'
    for name, digest in CHECKED_FILES.items():
        path = scripts / name
        require(path.is_file() and not path.is_symlink() and sha(path) == digest,
                'Accepted checker source changed: ' + name)
    work = Path(os.environ['RUNNER_TEMP']).resolve(strict=True) / 'injectivity-pr42-export-20261207'
    require(not work.is_relative_to(BASE) and not BASE.is_relative_to(work), 'Cache and validation paths overlap')
    return event, workspace, scripts, work


def prepare():
    _, _, scripts, work = guard()
    require(not work.exists() and not BASE.exists(), 'Fresh disposable validation and restore paths required')
    require(shutil.disk_usage(work.parent).free >= 20_000_000_000, 'Insufficient free runner disk for read-only validation/export')
    sys.path.insert(0, str(scripts))
    C = importlib.import_module('check_archive')
    P = importlib.import_module('prepare_inputs')
    pin = C.read_json(scripts / 'pin.json')
    C.validate_pin(pin)
    require(pin['source_commit'] == SOURCE_COMMIT and pin['helper_commit'] == HELPER_COMMIT and
            pin['run_id'] == 47761472850 and pin['job_id'] == 146436685934 and pin['run_attempt'] == 1,
            'Accepted original producer pin differs')
    ref = work / 'review'
    ref.mkdir(parents=True)
    (ref / 'packages').mkdir()
    (ref / 'compiler').mkdir()
    # These are the unchanged accepted source-checkout helpers. Its PR68-only
    # main entrypoint is not called, and its environment guard is not spoofed.
    P.checkout(ref / 'project', REPOSITORY, SOURCE_COMMIT)
    P.run(['git', '-C', ref / 'project', 'fetch', '--depth=1', '--no-tags', 'origin', C.BASELINE])
    C.git_inventory(ref / 'project', C.BASELINE)
    for name, (repository, commit) in C.PINS.items():
        P.checkout(ref / 'packages' / name, repository, commit)
    archive = ref / 'lean-4.36.0-linux.tar.zst'
    P.run(['curl', '--fail', '--location', '--silent', '--show-error', '--retry', '4',
           '--connect-timeout', '30', '--max-time', '900', '--output', archive, P.ARCHIVE_URL])
    require(archive.stat().st_size == P.ARCHIVE_BYTES and sha(archive) == C.ARCHIVE_SHA,
            'Official compiler archive bytes differ')
    P.run(['tar', '--zstd', '-xf', archive, '-C', ref / 'compiler'])
    compiler = ref / 'compiler/lean-4.36.0-linux'
    require(sha(compiler / 'bin/lean') == BINARY_SHA and (compiler / 'src/lean').is_dir() and
            (compiler / 'lib/lean').is_dir(), 'Official compiler foundation differs')
    archive.unlink()
    # The cache action will restore only the original four approved roots here.
    P.run(['sudo', 'install', '-d', '-o', str(os.getuid()), '-g', str(os.getgid()), BASE])
    guard()
    write_json(work / 'source-only-preparation.json', {
        'source_commit': SOURCE_COMMIT, 'checker_commit': CHECKER_COMMIT,
        'checked_files': CHECKED_FILES, 'compiler_binary_sha256': BINARY_SHA,
        'scope': 'Detached source checkouts and authenticated compiler bytes only; no Lean/Lake invocation.'})


def regular(path):
    require(path.is_absolute() and path.is_relative_to(BASE) and '..' not in path.parts,
            'Path is outside the original cache roots')
    require(path.resolve(strict=True).is_relative_to(BASE.resolve(strict=True)), 'Cache path escapes its root')
    require(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(), 'Cache member is not a regular file')
    for parent in path.parents:
        if parent == BASE.parent:
            break
        require(stat.S_ISDIR(parent.lstat().st_mode) and not parent.is_symlink(), 'Indirect cache ancestor')


def package():
    event, _, _, work = guard()
    require(os.environ.get('MATCHED_CACHE_KEY') == KEY, 'No fallback cache key is permitted')
    marker = BUILD / 'ci-cache-pin.json'
    regular(marker)
    require(read_json(marker) == MARKER, 'Original accepted producer marker differs')
    report_path = work / 'reports/acceptance-result.json'
    report = read_json(report_path)
    require(report['status'] == 'accepted-exact-scoped-artifact' and report['source_commit'] == SOURCE_COMMIT and
            report['helper_commit'] == HELPER_COMMIT and report['run_id'] == 47761472850 and
            report['run_attempt'] == 1 and report['job_id'] == 146436685934 and
            report['workflow_commit'] == WORKFLOW_COMMIT and report['artifact_id'] == 16038098420 and
            report['artifact_bytes'] == 29000774 and
            report['provider_zip_sha256'] == '22abffb1739686a1629d981aa7066ab850f5e1879af9924ebdc2baf9ba639390' and
            report['project_receipts'] == 3842 and report['external_sources'] == 8303 and
            report['complete_source_modules'] == 12145 and report['source_replay_count'] == 212 and
            report['fresh_target_count'] == 8 and report['fresh_output_parts'] == 48 and
            report['checker_sha256'] == CHECKED_FILES['check_archive.py'],
            'The unchanged complete original acceptance did not succeed')
    evidence = work / 'evidence/extracted'
    inventory = read_json(work / 'reports/authenticated-project-closure.json')
    require(sha(work / 'reports/authenticated-project-closure.json') == report['project_source_inventory_sha256'] and
            len(inventory['files']) == 3845 and inventory['source_commit'] == SOURCE_COMMIT,
            'Accepted complete source/configuration inventory differs')
    modules = sorted(name[:-5].replace('/', '.') for name in inventory['files']
                     if name.startswith('JainFirst/') and name.endswith('.lean'))
    require(len(modules) == len(set(modules)) == 3842, 'Accepted project-module inventory differs')
    selected, accepted = {}, {}

    def select(path, expected=None, same_as=None):
        regular(path)
        relative = str(path.relative_to(BASE))
        row = {'bytes': path.stat().st_size, 'sha256': sha(path)}
        require(expected is None or row['sha256'] == expected, 'Cached physical bytes differ: ' + relative)
        require(same_as is None or (row['bytes'] == same_as.stat().st_size and row['sha256'] == sha(same_as)),
                'Cached member differs from independently authenticated evidence: ' + relative)
        require(relative not in selected or selected[relative] == row, 'Conflicting duplicate export member')
        selected[relative] = row

    select(marker)
    for module in modules:
        require(re.fullmatch(r'JainFirst(?:\.[A-Za-z0-9_]+)*', module), 'Unexpected project module name')
        receipt = BUILD / 'receipts' / (module + '.json')
        log = BUILD / 'logs' / (module + '.log')
        select(receipt, same_as=evidence / 'receipts' / receipt.name)
        select(log, same_as=evidence / 'logs' / log.name)
        q = read_json(receipt)
        require(q['module'] == module and q['exit_code'] == 0 and q['stable'] is True and
                q['all_six_artifacts'] is True and 'verificationKind' not in q and
                q['source_and_imports_before'] == q['source_and_imports_after'] and
                sha(log) == q['log_sha256'], 'Accepted project receipt changed')
        stem = LIB / Path(*module.split('.'))
        outputs = [Path(str(stem) + suffix) for suffix in PARTS]
        require(set(q['artifacts']) == set(map(str, outputs)), 'Project output inventory differs')
        for output in outputs:
            select(output, expected=q['artifacts'][str(output)])
        if 'memoryRetry' in q:
            history = q['memoryRetry']['history']
            require(set(history) == {'receipt', 'log'}, 'Bounded retry-history inventory differs')
            for row in history.values():
                path = Path(row['path'])
                require(path.is_relative_to(BUILD / 'receipts/history'), 'History path is outside approved retry history')
                relative = path.relative_to(BUILD)
                select(path, expected=row['sha256'], same_as=evidence / relative)
        accepted[module] = {
            'receipt': str(receipt.relative_to(BASE)),
            'source_and_imports': q['source_and_imports_after'],
            'warningAsError': q['warningAsError'],
        }
    require(len([p for p in selected if p.startswith('unit-vector-flows-lean/')]) == 3842 * 6,
            'Not every accepted project output was selected exactly once')
    out = work / 'transport'
    require(not out.exists(), 'Refusing to overwrite an existing export')
    out.mkdir()
    record = {
        'schema': 'jain-transferable-project-checkpoint/v1',
        'repository': REPOSITORY, 'restored_cache_key': KEY, 'producer_marker': MARKER,
        'logical_base': str(BASE), 'files': selected, 'accepted_modules': accepted,
        'excluded_modules': {}, 'uncompressed_bytes': sum(row['bytes'] for row in selected.values()),
        'original_producer': {
            'run_id': 47761472850, 'run_attempt': 1, 'job_id': 146436685934,
            'source_commit': SOURCE_COMMIT, 'helper_commit': HELPER_COMMIT,
            'workflow_commit': WORKFLOW_COMMIT, 'artifact_id': 16038098420,
            'artifact_sha256': '22abffb1739686a1629d981aa7066ab850f5e1879af9924ebdc2baf9ba639390',
        },
        'export': {
            'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
            'workflow_commit': os.environ['GITHUB_SHA'], 'workflow_sha': os.environ['INJECTIVITY_EXPORT_WORKFLOW_SHA'],
            'workflow_ref': os.environ['INJECTIVITY_EXPORT_WORKFLOW_REF'],
            'ref': os.environ['GITHUB_REF'], 'head_sha': event['pull_request']['head']['sha'],
            'base_sha': event['pull_request']['base']['sha'], 'exporter_sha256': sha(Path(__file__)),
            'checker_commit': CHECKER_COMMIT, 'checker_sha256': CHECKED_FILES['check_archive.py'],
            'acceptance_result_sha256': sha(report_path),
            'authenticated_project_inventory_sha256': report['project_source_inventory_sha256'],
        },
        'scope': 'Legacy transport only. Full unchanged accepted evidence validation and every restored project output hash passed. No compiler ran, marker changed, cache saved, receipt translated or mathematical status granted. Consumers must repeat their source/import/configuration/compiler/receipt/log/six-output guards and fresh owned roots.',
    }
    write_json(out / 'inventory.json', record)
    archive = out / 'project-checkpoint.tar.gz'
    with tarfile.open(archive, 'w:gz', compresslevel=3, format=tarfile.PAX_FORMAT, dereference=True) as tar:
        for relative, row in sorted(selected.items()):
            path = BASE / relative
            regular(path)
            require(path.stat().st_size == row['bytes'] and sha(path) == row['sha256'], 'Selected input changed before packaging')
            tar.add(path, arcname=relative, recursive=False)
        tar.add(out / 'inventory.json', arcname='inventory.json', recursive=False)
    guard()
    require(read_json(marker) == MARKER, 'The original marker changed during export')
    for relative, row in selected.items():
        path = BASE / relative
        regular(path)
        require(path.stat().st_size == row['bytes'] and sha(path) == row['sha256'], 'Selected input changed after packaging')
    metadata = {
        'schema': 'jain-project-checkpoint-archive/v1',
        'archive_bytes': archive.stat().st_size, 'archive_sha256': sha(archive),
        'inventory_sha256': sha(out / 'inventory.json'), 'modules': len(accepted),
        'files': len(selected), 'uncompressed_bytes': record['uncompressed_bytes'],
        'restored_cache_key': KEY, 'producer_marker': MARKER,
        'export_run_id': os.environ['GITHUB_RUN_ID'],
    }
    write_json(out / 'archive.json', metadata)
    require({p.name for p in out.iterdir()} == {'archive.json', 'inventory.json', 'project-checkpoint.tar.gz'},
            'Unexpected transport publication member')
    with open(os.environ['GITHUB_OUTPUT'], 'a') as output:
        output.write('archive-sha256=' + metadata['archive_sha256'] + '\n')
        output.write('inventory-sha256=' + metadata['inventory_sha256'] + '\n')
    print('INJECTIVITY_PR42_CHECKPOINT_ARCHIVE ' + json.dumps(metadata, sort_keys=True), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['prepare', 'package'])
    args = parser.parse_args()
    {'prepare': prepare, 'package': package}[args.action]()
