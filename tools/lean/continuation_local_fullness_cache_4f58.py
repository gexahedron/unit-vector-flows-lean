#!/usr/bin/env python3
"""Read and qualify a pinned main cache; export dependency progress, never proof acceptance.

No project Lean compilation is permitted.  Native Lake --no-build --rehash is
the compatibility gate.  Exported modules have a closed project dependency
graph, exact source hashes, and all six original artifact companions.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import inspect
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time

REPOSITORY = 'gexahedron/unit-vector-flows-lean'
PROOF = '97e6f22afdf2912aba9f2cba4dfe3098a1c77c26'
DONOR = '8dff0128950400292d98f16e584be93e058ac31e'
RUN = 48169698680
ARTIFACT = 16223281123
ARTIFACT_BYTES = 3599096777
ARTIFACT_DIGEST = 'sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f'
OWNED_PREFIX = 'JainFirst.Unconditional.ContinuationPreglueResidual.'
ROOTS = [
    'JainFirst.Unconditional.ContinuationBreakingFrames.Paper',
    'JainFirst.Unconditional.ContinuationBreakingPreglue.Paper',
    'JainFirst.Unconditional.ContinuationChordEnds.Families',
    'JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected',
    'JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedEndJets',
    'JainFirst.Unconditional.ContinuationActualIndex.ActualCompactFirstJetComposition',
    'JainFirst.Analysis.CompactRangeSuperposition',
]
PARTS = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
HASHES = {}


def sha(path):
    path = Path(path)
    before = path.stat()
    token = (before.st_size, before.st_mtime_ns, before.st_ino)
    key = str(path.resolve())
    if key not in HASHES or HASHES[key][0] != token:
        with path.open('rb') as f:
            value = hashlib.file_digest(f, 'sha256').hexdigest()
        after = path.stat()
        if token != (after.st_size, after.st_mtime_ns, after.st_ino):
            raise ValueError('File changed while hashing: ' + str(path))
        HASHES[key] = (token, value)
    return HASHES[key][1]


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')


def get(args, repo, env=None):
    return subprocess.check_output(args, cwd=repo, env=env, text=True).strip()


def source_pin(repo):
    if get(['git', 'rev-parse', 'HEAD'], repo) != PROOF:
        raise ValueError('Wrong pinned proof checkout')
    subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--', 'JainFirst',
                    'lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
                    'tools/lean/ci.py', 'tools/lean/lean_gate.py'], cwd=repo, check=True)


def common_environment(repo, state, ci):
    output, abi_key, HERE = ci.output, ci.abi_key, ci.HERE
    current = ci.identity(repo)
    cache = ci.cache_root(state) / ci.abi_key(current)
    cache.mkdir(parents=True, exist_ok=True)
    jobs, memory = 1, 10000
    original = inspect.getsource(ci.build)
    copied = inspect.getsource(common_environment)
    begin = '    env = os.environ.copy()\n'
    if copied[copied.index(begin):copied.index('    return env\n')] != original[
            original.index(begin):original.index('    summary = {')]:
        raise ValueError('Hydration environment differs from unchanged common build')
    env = os.environ.copy()
    env.update(LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
               LAKE_CACHE_DIR=str(cache))
    # Lake may start many dependency processes. Gate those processes across
    # workspaces sharing this cache, while leaving its incremental scheduler intact.
    prefix = Path(output(["lean", "--print-prefix"], repo))
    # Lake resolves LEAN back to <sysroot>/bin/lean. Give it a private view of
    # the official installation, with only that executable replaced by our gate.
    # All other files are read through links; the official toolchain is untouched.
    overlay = state / "toolchains" / abi_key(current)
    (overlay / "bin").mkdir(parents=True, exist_ok=True)
    for p in prefix.iterdir():
        if p.name != "bin" and not (overlay / p.name).exists():
            (overlay / p.name).symlink_to(p, target_is_directory=p.is_dir())
    for p in (prefix / "bin").iterdir():
        if p.name != "lean" and not (overlay / "bin" / p.name).exists():
            (overlay / "bin" / p.name).symlink_to(p)
    gate = overlay / "bin" / "lean"
    shutil.copyfile(HERE.with_name("lean_gate.py"), gate)
    gate.chmod(0o755)
    env.update(LEAN=str(gate), LEAN_SYSROOT=str(overlay), LAKE_OVERRIDE_LEAN="true",
               JAIN_REAL_LEAN=str(prefix / "bin" / "lean"),
               JAIN_LEAN_SLOTS=str(cache / "worker-slots"),
               JAIN_LEAN_JOBS=str(jobs), JAIN_LEAN_MEMORY_MIB=str(memory))
    return env


def fetch(repo, state, out, ci):
    source_pin(repo)
    def api(endpoint, name):
        value = json.loads(get(['gh', 'api', f'repos/{REPOSITORY}/{endpoint}'], repo))
        write(out / name, value)
        return value
    run = api(f'actions/runs/{RUN}/attempts/1', 'producer-run.json')
    artifact = api(f'actions/artifacts/{ARTIFACT}', 'producer-artifact.json')
    if not (run['id'] == RUN and run['head_sha'] == DONOR and run['run_attempt'] == 1
            and run['head_repository']['full_name'] == REPOSITORY and run['head_branch'] == 'main'
            and run['path'] == '.github/workflows/lean-ci.yml' and run['event'] == 'push'
            and run['status'] == 'completed' and run['conclusion'] == 'success'):
        raise ValueError('Donor producer identity mismatch')
    if not (artifact['id'] == ARTIFACT and not artifact['expired']
            and artifact['size_in_bytes'] == ARTIFACT_BYTES
            and artifact['digest'] == ARTIFACT_DIGEST
            and artifact['workflow_run']['id'] == RUN
            and artifact['workflow_run']['head_sha'] == DONOR):
        raise ValueError('Donor artifact identity mismatch')
    write(out / 'provenance.json', {
        'acceptance': 'none', 'kind': 'dependency-cache-progress-only',
        'proof_commit': PROOF, 'donor_commit': DONOR, 'donor_run': RUN,
        'identity': ci.identity(repo), 'controller_sha256': sha(Path(__file__)),
        'controller_commit': get(['git', 'rev-parse', 'HEAD'], Path(__file__).parents[2]),
        'workflow': {k: os.environ.get(k) for k in ('GITHUB_SHA', 'GITHUB_RUN_ID',
            'GITHUB_RUN_ATTEMPT', 'GITHUB_WORKFLOW_SHA', 'GITHUB_EVENT_NAME')},
        'common_helpers': {p: sha(repo / p) for p in
            (*ci.CONFIGS, 'tools/lean/ci.py', 'tools/lean/lean_gate.py')},
        'created_unix': time.time(),
    })
    ci.fetch(repo, state, REPOSITORY, RUN, False, 1)


def source_graph(repo, out, ci):
    source_pin(repo)
    compiler = os.environ['JAIN_REAL_LEAN']
    graph, pending = {}, list(ROOTS)
    while pending:
        module = pending.pop()
        if module in graph:
            continue
        if module.startswith(OWNED_PREFIX):
            raise ValueError('Owned proof root must not enter dependency cache export')
        source = ci.module_source(repo, module)
        imports, paths = [], []
        for name in get([compiler, '--src-deps', str(source)], repo).splitlines():
            path = Path(name)
            if not path.is_absolute():
                path = repo / path
            path = path.resolve()
            if not path.is_file():
                raise ValueError('Missing source input: ' + name)
            paths.append(path)
            if path.is_relative_to(repo):
                rel = path.relative_to(repo).as_posix()
                if rel.startswith('JainFirst/') or rel == 'JainFirst.lean':
                    imports.append(rel[:-5].replace('/', '.'))
        graph[module] = {
            'source': source.relative_to(repo).as_posix(), 'source_sha256': sha(source),
            'project_imports': sorted(set(imports)),
            'source_inputs': {str(p): sha(p) for p in paths},
        }
        pending.extend(imports)
    lock = json.loads((repo / 'lake-manifest.json').read_text())
    packages = []
    for package in lock['packages']:
        path = repo / lock['packagesDir'] / package['name']
        if package['type'] != 'git' or get(['git', 'rev-parse', 'HEAD'], path) != package['rev']:
            raise ValueError('Locked package revision mismatch')
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=path, check=True)
        packages.append({'name': package['name'], 'revision': package['rev']})
    write(out / 'source-graph.json', {'proof_commit': PROOF, 'roots': ROOTS,
        'modules': graph, 'packages': packages, 'acceptance': 'none'})


def probe(repo, state, out, ci):
    source_pin(repo)
    env = common_environment(repo, state, ci)
    cmd = ['lake', 'env', sys.executable, str(Path(__file__).resolve()),
           '--repo', str(repo), '--output', str(out), '_sources']
    if ci.run_logged(cmd, repo, env, out / 'source-graph.log'):
        raise ValueError('Native source graph qualification failed')
    cmd = ['lake', '--no-build', '--rehash', '--no-ansi', '--wfail', 'build',
           *['+' + m + ':olean' for m in ROOTS]]
    code = ci.run_logged(cmd, repo, env, out / 'native-hydration.log')
    write(out / 'native-hydration.json', {'command': cmd, 'exit_code': code,
        'acceptance': 'none', 'project_compilation_permitted': False})
    if code not in (0, 3):
        raise ValueError('Native no-build probe failed outside the cache-miss result')
    cmd = ['lake', 'env', sys.executable, str(Path(__file__).resolve()),
           '--repo', str(repo), '--output', str(out), '_export']
    if ci.run_logged(cmd, repo, env, out / 'export.log'):
        raise ValueError('Dependency export failed')


def export(repo, out, ci):
    source_pin(repo)
    graph = json.loads((out / 'source-graph.json').read_text())['modules']
    present, missing = {}, []
    for module, row in graph.items():
        stem = repo / '.lake/build/lib/lean' / Path(*module.split('.'))
        paths = [stem.parent / (stem.name + ext) for ext in PARTS]
        if sha(repo / row['source']) != row['source_sha256']:
            raise ValueError('Source changed during native hydration')
        if all(p.is_file() for p in paths):
            present[module] = paths
        else:
            missing.append(module)
    excluded = set(missing)
    while True:
        enlarged = excluded | {m for m, row in graph.items()
            if any(d in excluded for d in row['project_imports'])}
        if enlarged == excluded:
            break
        excluded = enlarged
    eligible = sorted(set(present) - excluded)
    native = os.environ['JAIN_REAL_LEAN']
    records, members, inventory = {}, [], {}
    for module in eligible:
        row = dict(graph[module])
        source = repo / row['source']
        dependencies = get([native, '--deps', str(source)], repo).splitlines()
        inputs = {}
        for name in dependencies:
            p = Path(name)
            if not p.is_absolute():
                p = repo / p
            if not p.is_file():
                raise ValueError('Missing native imported artifact: ' + str(p))
            companions = [p.parent / (p.stem + ext) for ext in PARTS] if p.suffix == '.olean' else [p]
            for body in companions:
                if body.is_file():
                    inputs[str(body)] = sha(body)
        row['import_artifacts_sha256'] = inputs
        row['artifacts'] = {}
        for path in [source, *present[module]]:
            arc = path.relative_to(repo).as_posix()
            digest = sha(path)
            inventory[arc] = digest
            members.append((arc, path, path.stat().st_size))
            if path != source:
                row['artifacts'][arc] = digest
        records[module] = row
    # Use bounded standalone parts so each ordinary GitHub artifact is <512 MiB.
    parts, group, size = [], [], 0
    for item in members:
        if group and size + item[2] > 128 * 1024 * 1024:
            parts.append(group); group, size = [], 0
        group.append(item); size += item[2]
    if group:
        parts.append(group)
    if len(parts) > 32:
        raise ValueError('More than the 32 published bounded part slots')
    part_records = []
    for i, group in enumerate(parts):
        path = out / 'parts' / f'part-{i:02}.tar.gz'
        path.parent.mkdir(parents=True, exist_ok=True)
        with tarfile.open(path, 'w:gz', compresslevel=3, dereference=True) as tar:
            for arc, body, _ in group:
                if sha(body) != inventory[arc]:
                    raise ValueError('Artifact changed before serialization')
                tar.add(body, arcname=arc, recursive=False)
                if sha(body) != inventory[arc]:
                    raise ValueError('Artifact changed during serialization')
        if path.stat().st_size > 240 * 1024 * 1024:
            raise ValueError('Part exceeds bounded transport limit')
        part_records.append({'part': path.name, 'bytes': path.stat().st_size,
            'sha256': sha(path), 'members': [arc for arc, _, _ in group]})
    write(out / 'dependency-export.json', {
        'schema': 'jain-39a2-native-dependency-cache-export-v1',
        'acceptance': 'dependency-progress-only-no-owned-roots', 'proof_commit': PROOF,
        'donor_commit': DONOR, 'compiler_sha256': sha(native),
        'source_count': len(graph), 'qualified_count': len(eligible),
        'missing_body_modules': missing, 'excluded_transitive_modules': sorted(excluded),
        'modules': records, 'inventory': inventory, 'parts': part_records,
    })
    write(out / 'summary.json', {'source_count': len(graph), 'qualified_count': len(eligible),
        'missing_body_count': len(missing), 'excluded_transitive_count': len(excluded),
        'parts': part_records, 'acceptance': 'dependency-progress-only-no-owned-roots'})
    print(f'Qualified {len(eligible)}/{len(graph)} project dependencies; '
          f'{len(missing)} missing body sets; {len(parts)} bounded transport parts', flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', required=True, type=Path)
    ap.add_argument('--output', required=True, type=Path)
    ap.add_argument('command', choices=['fetch', 'probe', '_sources', '_export'])
    args = ap.parse_args()
    repo, out = args.repo.resolve(), args.output.resolve()
    state = repo / '.lean-ci'; state.mkdir(exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    spec = importlib.util.spec_from_file_location('common_ci', repo / 'tools/lean/ci.py')
    ci = importlib.util.module_from_spec(spec); spec.loader.exec_module(ci)
    if args.command == 'fetch': fetch(repo, state, out, ci)
    elif args.command == 'probe': probe(repo, state, out, ci)
    elif args.command == '_sources': source_graph(repo, out, ci)
    else: export(repo, out, ci)


if __name__ == '__main__':
    main()
