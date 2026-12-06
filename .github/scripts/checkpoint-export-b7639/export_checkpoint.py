#!/usr/bin/env python3
"""Export existing successful project outputs without compiling or accepting proofs.

This must run in PR25's legitimate pull_request context after restoring its one
recorded checkpoint. It reads cached files only, and writes a new transferable
archive. Every consumer must rerun the original source/import/output guards.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import tarfile


BASE = Path('/workspace/scratch/33b22a72589c')
BUILD = BASE / 'build'
LIB = BASE / 'unit-vector-flows-lean/.lake/build/lib/lean'
OUT = Path(os.environ.get('RUNNER_TEMP', '/tmp')) / 'jain-checkpoint-export-b7639'
KEY = 'trine-native-continuity-v5-linux-x64-ecb52-run-47680314318-attempt-1'
REPO = 'gexahedron/unit-vector-flows-lean'
BASE_BRANCH = 'codex/base-conservation-verification-20261206-33b22'
HEAD_BRANCH = 'codex/trine-compact-escape-verification-20261206-ecb52'
EXPECTED_MARKER = {
    'schema': 'trine-native-continuity-exact-source-cache/v5',
    'source_commit': 'd010a74756087defeed24f3642741535cae8a0d6',
    'original_baseline_source': '1cabafaff1e8a0c9833e419511dd08a774218a27',
    'compiler_sha256': 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
    'run_id': '47680314318',
    'run_attempt': '1',
    'scope': 'Per-module receipt and full changed-source replay guards remain mandatory on restoration.',
}
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
REQUIRED = {
    'JainFirst.Unconditional.TrineCoherentCorrections.Main',
    'JainFirst.Unconditional.TrineCoherentCorrections.Regional',
    'JainFirst.Pairwise.NativeTrineRegionalFamilyFinite',
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    result = hashlib.sha256()
    with Path(path).open('rb') as handle:
        for data in iter(lambda: handle.read(1024 * 1024), b''):
            result.update(data)
    return result.hexdigest()


def regular(path):
    """Reject link escape in every restored path component, not only the leaf."""
    require(path.is_absolute() and '..' not in path.parts, 'Noncanonical cache path')
    require(path.is_relative_to(BASE), 'Export outside the cache root')
    require(path.resolve(strict=True).is_relative_to(BASE.resolve(strict=True)),
            'Resolved export path escapes the cache root')
    require(path.is_file() and not path.is_symlink(), 'Missing or linked file: ' + str(path))
    for parent in path.parents:
        if parent == BASE.parent:
            break
        require(not parent.is_symlink(), 'Linked cache directory: ' + str(parent))


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def guard():
    require(os.environ.get('GITHUB_ACTIONS') == 'true'
            and os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('RUNNER_OS') == 'Linux', 'Requires an isolated hosted Linux job')
    require(os.environ.get('GITHUB_REPOSITORY') == REPO
            and os.environ.get('GITHUB_EVENT_NAME') == 'pull_request'
            and os.environ.get('GITHUB_REF') == 'refs/pull/25/merge'
            and os.environ.get('GITHUB_BASE_REF') == BASE_BRANCH
            and os.environ.get('GITHUB_HEAD_REF') == HEAD_BRANCH,
            'Requires the actual owning pull request context')
    event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    require(event['action'] == 'labeled' and event['number'] == 25
            and event['label']['name'] == 'documentation'
            and event['pull_request']['head']['repo']['full_name'] == REPO,
            'Requires the selected label on the same-repository owner PR')
    require(os.environ.get('JAIN_RESTORED_CACHE_KEY') == KEY, 'The restored cache key differs')
    marker = BUILD / 'ci-cache-pin.json'
    regular(marker)
    require(json.loads(marker.read_text()) == EXPECTED_MARKER, 'The recorded producer marker differs')
    return event


def main():
    event = guard()
    require(not OUT.exists(), 'Refusing to overwrite an earlier export')
    OUT.mkdir()
    selected = {}
    accepted = {}
    excluded = {}

    def select(path):
        regular(path)
        relative = str(path.relative_to(BASE))
        row = {'bytes': path.stat().st_size, 'sha256': sha(path)}
        require(relative not in selected or selected[relative] == row, 'A selected input changed')
        selected[relative] = row
        return row

    select(BUILD / 'ci-cache-pin.json')
    for receipt_path in sorted((BUILD / 'receipts').glob('JainFirst*.json')):
        name = receipt_path.stem
        if not re.fullmatch(r'JainFirst(?:\.[A-Za-z0-9_]+)*', name):
            continue
        try:
            regular(receipt_path)
            q = json.loads(receipt_path.read_text())
            require(q.get('module') == name and q.get('exit_code') == 0 and q.get('stable') is True,
                    'Not a successful stable receipt')
            require(q.get('source_and_imports_before') == q.get('source_and_imports_after'),
                    'Invocation input snapshots differ')
            stem = LIB / Path(*name.split('.'))
            paths = [Path(str(stem) + suffix) for suffix in PARTS]
            require(q.get('all_six_artifacts') is True, 'Incomplete recorded output set')
            require(set(q.get('artifacts', {})) == set(map(str, paths)), 'Unexpected output path set')
            for path in paths:
                regular(path)
                require(sha(path) == q['artifacts'][str(path)], 'An output differs from its receipt')
            log = BUILD / 'logs' / (name + '.log')
            regular(log)
            require(sha(log) == q.get('log_sha256'), 'Compiler log differs from receipt')
            require(q.get('verificationKind') != 'exact-input-shared-project-reuse',
                    'Copied producer evidence needs an additional closure and is not exported here')
            history = []
            if 'memoryRetry' in q:
                envelope = q['memoryRetry']
                require(set(envelope.get('history', {})) == {'receipt', 'log'},
                        'The recorded retry-history keys differ')
                for item in envelope['history'].values():
                    path = Path(item['path'])
                    regular(path)
                    require(path.is_relative_to(BUILD / 'receipts/history')
                            and sha(path) == item['sha256'], 'Memory-retry history differs')
                    history.append(path)
                require(len(history) == 2 and history[0] != history[1],
                        'The recorded retry-history pair is missing or duplicated')
            for path in [receipt_path, log, *paths, *history]:
                select(path)
            accepted[name] = {
                'receipt': str(receipt_path.relative_to(BASE)),
                'source_and_imports': q['source_and_imports_after'],
                'warningAsError': q.get('warningAsError'),
            }
        except (RuntimeError, ValueError, OSError, KeyError) as error:
            excluded[name] = str(error)
    require(REQUIRED <= set(accepted), 'Required coherent-family prerequisites absent: '
            + ', '.join(sorted(REQUIRED - set(accepted))))
    require(len(accepted) >= 1000, 'Unexpectedly small project checkpoint')
    total = sum(row['bytes'] for row in selected.values())
    require(total < 4_000_000_000, 'Unexpectedly large project checkpoint')
    inventory = {
        'schema': 'jain-transferable-project-checkpoint/v1',
        'repository': REPO,
        'restored_cache_key': KEY,
        'producer_marker': EXPECTED_MARKER,
        'logical_base': str(BASE),
        'export': {
            'run_id': os.environ['GITHUB_RUN_ID'],
            'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
            'workflow_commit': os.environ['GITHUB_SHA'],
            'workflow_sha': os.environ['JAIN_EXPORT_WORKFLOW_SHA'],
            'ref': os.environ['GITHUB_REF'],
            'head_sha': event['pull_request']['head']['sha'],
            'base_sha': event['pull_request']['base']['sha'],
            'exporter_sha256': sha(__file__),
        },
        'files': selected,
        'accepted_modules': accepted,
        'excluded_modules': excluded,
        'uncompressed_bytes': total,
        'scope': 'Transfer only. Source identities, all dependency inputs, compiler identity and output hashes must be checked again by the consumer; no new Lean invocation or proof-status credit.',
    }
    write_json(OUT / 'inventory.json', inventory)
    archive = OUT / 'project-checkpoint.tar.gz'
    with tarfile.open(archive, 'w:gz', compresslevel=3, format=tarfile.PAX_FORMAT,
                      dereference=True) as tar:
        for relative, row in selected.items():
            path = BASE / relative
            regular(path)
            require(path.stat().st_size == row['bytes'] and sha(path) == row['sha256'],
                    'Input changed during export: ' + relative)
            tar.add(path, arcname=relative, recursive=False)
        tar.add(OUT / 'inventory.json', arcname='inventory.json', recursive=False)
    guard()
    for relative, row in selected.items():
        require(sha(BASE / relative) == row['sha256'], 'Input changed after archiving: ' + relative)
    write_json(OUT / 'archive.json', {
        'schema': 'jain-project-checkpoint-archive/v1',
        'archive_bytes': archive.stat().st_size,
        'archive_sha256': sha(archive),
        'inventory_sha256': sha(OUT / 'inventory.json'),
        'modules': len(accepted),
        'files': len(selected),
        'uncompressed_bytes': total,
        'restored_cache_key': KEY,
        'producer_marker': EXPECTED_MARKER,
        'export_run_id': os.environ['GITHUB_RUN_ID'],
    })
    print(json.dumps({'exported_modules': len(accepted), 'excluded_modules': len(excluded),
                      'bytes': total, 'archive_bytes': archive.stat().st_size}))


if __name__ == '__main__':
    main()
