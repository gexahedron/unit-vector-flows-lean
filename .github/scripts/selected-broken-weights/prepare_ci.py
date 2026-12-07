#!/usr/bin/env python3
"""Prepare exact selected cylindrical weights and disc jets proof sources on one disposable hosted runner."""
import json
import os
from pathlib import Path
import shutil
import subprocess

from ci_common import BASE, REPO, BUILD, TOOLCHAIN, SOURCE_HEAD, BINARY_SHA, SCRIPTS
from ci_common import guard, require, sha, write_json

ARCHIVE_URL = 'https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst'
ARCHIVE_SHA = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
ARCHIVE_BYTES = 607649028


def main():
    guard(prepared=False)
    require(not BASE.exists() and not TOOLCHAIN.parent.exists(),
            'Refuse existing mirrored workspace/toolchain paths')
    proof = Path(os.environ['GITHUB_WORKSPACE']) / 'proof'
    head = subprocess.check_output(['git', '-C', str(proof), 'rev-parse', 'HEAD'], text=True).strip()
    require(head == SOURCE_HEAD, 'The separate proof checkout must be the exact published selected cylindrical weights and disc jets head')
    subprocess.run(['sudo', 'install', '-d', '-o', str(os.getuid()), '-g', str(os.getgid()),
                    str(BASE), str(TOOLCHAIN.parent)], check=True)
    write_json(BASE / '.selected-broken-weights-ci-owned.json', {'run_id': os.environ['GITHUB_RUN_ID'],
               'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'], 'source_commit': SOURCE_HEAD})
    BUILD.mkdir()
    removed = []
    for path in ['/usr/share/dotnet', '/usr/local/lib/android', '/opt/ghc',
                 '/usr/local/.ghcup', '/usr/share/swift', '/opt/hostedtoolcache/CodeQL']:
        if shutil.disk_usage(BASE).free >= 24_000_000_000:
            break
        if Path(path).exists():
            subprocess.run(['sudo', 'rm', '-rf', '--', path], check=True)
            removed.append(path)
    write_json(BUILD / 'disk-preflight.json', {'removed_unused_hosted_sdks': removed,
               'free_bytes': shutil.disk_usage(BASE).free, 'required_free_bytes': 24_000_000_000})
    require(shutil.disk_usage(BASE).free >= 24_000_000_000, 'Insufficient disposable runner disk')
    subprocess.run(['git', '-C', str(proof), 'worktree', 'add', '--detach', str(REPO), SOURCE_HEAD], check=True)
    spec = json.loads((SCRIPTS / 'expected-sources.json').read_text())
    require({p: sha(REPO / p) for p in spec['files']} == spec['files'], 'Frozen sources differ')
    require({p: sha(REPO / p) for p in spec['dependency_files']} == spec['dependency_files'], 'Pinned unchanged universal dependency sources differ')
    for path in SCRIPTS.iterdir():
        if path.is_file() and path.suffix in {'.py', '.json', '.txt', '.lean'}:
            shutil.copyfile(path, BUILD / path.name)
    shutil.copyfile(SCRIPTS / 'targets.txt', BUILD / 'new-targets.txt')
    archive = BASE / 'lean-4.36.0-linux.tar.zst'
    subprocess.run(['curl', '--fail', '--location', '--retry', '4', '--connect-timeout', '30',
                    '--max-time', '900', '--output', str(archive), ARCHIVE_URL], check=True)
    require(archive.stat().st_size == ARCHIVE_BYTES and sha(archive) == ARCHIVE_SHA,
            'Official Lean archive hash/size mismatch')
    subprocess.run(['tar', '--zstd', '-xf', str(archive), '-C', str(TOOLCHAIN.parent)], check=True)
    require(sha(TOOLCHAIN / 'bin/lean') == BINARY_SHA, 'Installed Lean binary mismatch')
    archive.unlink()
    write_json(BUILD / 'ci-prepare.json', {'schema': 'base-conservation-ci-preparation/v1',
               'proof_source_commit': SOURCE_HEAD, 'workflow_commit': os.environ['GITHUB_SHA'],
               'workflow_sha': os.environ.get('CONSERVATION_CI_WORKFLOW_SHA'), 'files': spec['files'],
               'dependency_source_commit': spec['dependency_source_commit'], 'dependency_files': spec['dependency_files'],
               'toolchain_archive_sha256': ARCHIVE_SHA, 'compiler_sha256': BINARY_SHA,
               'logical_base': str(BASE), 'logical_repo': str(REPO), 'logical_lean': str(TOOLCHAIN / 'bin/lean')})


if __name__ == '__main__':
    main()
