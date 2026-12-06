#!/usr/bin/env python3
"""Prepare one isolated, public GitHub-hosted ordinary-boundary validation job."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

URL = 'https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst'
ARCHIVE_SHA = '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
ARCHIVE_BYTES = 607649028
BINARY_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
BRANCH = 'refs/heads/codex/verify-ordinary-boundary-20261205-cbf0'
SPECIFICATION_FINALIZED = True  # Source/audit contract frozen; exact27 immutable input hashes remain mandatory below.


def sha(path):
    value = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''): value.update(block)
    return value.hexdigest()


def require(condition, message):
    if not condition: raise RuntimeError(message)


def main():
    require(SPECIFICATION_FINALIZED, 'V3 source/audit specification is pending; no runner preparation is permitted')
    require(os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('RUNNER_OS') == 'Linux'
            and os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted',
            'This setup may run only on a GitHub-hosted Linux runner')
    require(os.environ.get('GITHUB_REPOSITORY') == 'gexahedron/unit-vector-flows-lean'
            and os.environ.get('GITHUB_REF') == BRANCH, 'Unexpected repository or CI branch')
    base = Path(os.environ['ORDINARY_CI_BASE']).absolute()
    toolchain = Path(os.environ['ORDINARY_CI_TOOLCHAIN']).absolute()
    workspace = Path(os.environ['GITHUB_WORKSPACE']).absolute()
    repo = base / 'unit-vector-flows-lean'
    require(base.is_relative_to(Path(os.environ['RUNNER_TEMP']).absolute()), 'Base must be private runner temporary storage')
    require(toolchain == base / 'toolchain/lean-4.36.0-linux', 'Unexpected private toolchain location')
    base.mkdir(parents=True, exist_ok=True)
    build = base / 'build'; build.mkdir(exist_ok=True)
    before = shutil.disk_usage(base).free
    removed = []
    # These are unused preinstalled SDKs on this disposable hosted VM, never
    # repository data, the runner itself, or our pinned Lean installation.
    for path in ['/usr/share/dotnet', '/usr/local/lib/android', '/opt/ghc', '/usr/local/.ghcup',
                 '/usr/share/swift', '/opt/hostedtoolcache/CodeQL']:
        if shutil.disk_usage(base).free >= 24_000_000_000: break
        if Path(path).exists():
            subprocess.run(['sudo', 'rm', '-rf', '--', path], check=True)
            removed.append(path)
    free = shutil.disk_usage(base).free
    capacity = {'free_before_cleanup': before, 'free_after_cleanup': free,
                'removed_unused_sdks': removed, 'required_free_bytes': 24_000_000_000}
    (build / 'ci-disk-preflight.json').write_text(json.dumps(capacity, indent=2) + '\n')
    require(free >= 24_000_000_000, 'Insufficient disk after fixed SDK cleanup; see ci-disk-preflight.json')
    head = os.environ['GITHUB_SHA']
    require(not repo.exists(), 'Refuse an existing validation worktree')
    subprocess.run(['git', '-C', str(workspace), 'worktree', 'add', '--detach', str(repo), head], check=True)
    actual_head = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    require(actual_head == head, 'Worktree HEAD does not equal the provider commit')
    scripts = repo / '.github/scripts/ordinary-boundary'
    expected = json.loads((scripts / 'expected-sources.json').read_text())
    require(expected.get('schema') == 'ordinary-ci-frozen-sources/v3' and len(expected['files']) == 27,
            'Unexpected frozen source/config inventory')
    current = {name: sha(repo / name) for name in expected['files']}
    require(current == expected['files'], 'Source or configuration differs from reviewed input hashes')
    require(repo.stat().st_dev == build.stat().st_dev, 'Collector staging and evidence destination must share a filesystem')
    for source, target in [('lean_build.py', 'lean_build.py'), ('collect_ordinary_evidence.py', 'collect_ordinary_evidence.py'),
                           ('targets.txt', 'new-targets.txt')]:
        shutil.copyfile(scripts / source, build / target)
    archive = base / 'lean-4.36.0-linux.tar.zst'
    subprocess.run(['curl', '--fail', '--location', '--retry', '4', '--connect-timeout', '30',
                    '--max-time', '900', '--output', str(archive), URL], check=True)
    require(archive.stat().st_size == ARCHIVE_BYTES and sha(archive) == ARCHIVE_SHA,
            'Official Lean archive size/hash mismatch')
    toolchain.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['tar', '--zstd', '-xf', str(archive), '-C', str(toolchain.parent)], check=True)
    require(sha(toolchain / 'bin/lean') == BINARY_SHA, 'Installed compiler binary hash mismatch')
    archive.unlink()
    report = {'schema': 'ordinary-ci-preparation/v3', 'repository_head': actual_head,
              'prepared_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
              'source_base_commit': expected['base_commit'], 'source_hashes': current,
              'disk_preflight': capacity, 'free_after_toolchain': shutil.disk_usage(base).free,
              'toolchain': {'release': 'v4.36.0', 'archive_url': URL, 'archive_sha256': ARCHIVE_SHA,
                            'archive_bytes': ARCHIVE_BYTES, 'lean_binary_sha256': BINARY_SHA}}
    (build / 'ci-prepare.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2), flush=True)


if __name__ == '__main__': main()
