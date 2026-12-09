#!/usr/bin/env python3
"""Pinned native-cache hydration and unchanged common fresh checks for one action.

No cold project build is permitted.  Native hydration must succeed before the
common strict checker compiles all twelve owned roots, including the exhaustive
audit.  Packaging exports raw evidence even on failure, never borrowed bodies.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time
import traceback

# Root supplies and reviews this exact saved proof commit before publication.
PROOF = 'b119f8847cc60d730bcfb54a83cc58eb34cc08ae'
REPOSITORY = 'gexahedron/unit-vector-flows-lean'
ACTION = 'continuation-maps--breaking-preglue-error'
PREFIX = 'JainFirst.Unconditional.ContinuationPreglueResidual.'
MANIFEST = 'ci/lean/contributions/continuation-preglue-residual-20261209-39a2.json'
HELPER = 'tools/lean/continuation_residual_cache_39a2.py'
HELPER_SHA256 = '223c873c82978c5f4877b138aefe671a65dc428a51ee3c4448275fd7d87ad416'
WORKFLOW = '.github/workflows/continuation-residual-verify-39a2.yml'
CONTROLLER = 'tools/lean/continuation_residual_verify_39a2.py'
OWNED = sorted(PREFIX + name for name in (
    'Window', 'Frame', 'Norm', 'Core', 'Compact', 'Moving', 'EndJets',
    'CoordinateJets', 'Paper', 'Main', 'Consumer', 'Audit'))


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')


def get(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def modules(repo, ci):
    specification = json.loads((repo / MANIFEST).read_text())
    if (specification['action'] != ACTION or specification['audits'] != [PREFIX + 'Audit']
            or sorted(set(specification['roots'] + specification['audits'])) != OWNED):
        raise ValueError('Wrong original action or owned/audit manifest')
    plan = ci.plan(repo, contribution=repo / MANIFEST)
    if plan['source_commit'] != PROOF or plan['roots'] != OWNED or plan['whole_project']:
        raise ValueError('Fresh plan differs from pinned owned roots')
    return plan


def controls(repo, out, ci, cache, controller_repo):
    if not re.fullmatch('[0-9a-f]{40}', PROOF):
        raise ValueError('Exact proof commit must be supplied before publication')
    if sha(controller_repo / HELPER) != HELPER_SHA256:
        raise ValueError('Reviewed native-cache helper changed')
    # The reviewed helper functions remain byte-for-byte unchanged.  Their source
    # pin is instantiated with this controller's explicitly reviewed new proof pin.
    cache.PROOF = PROOF
    cache.source_pin(repo)
    controller_commit = get(['git', 'rev-parse', 'HEAD'], controller_repo)
    if os.environ.get('GITHUB_ACTIONS') == 'true':
        if (os.environ.get('GITHUB_REPOSITORY') != REPOSITORY
                or os.environ.get('GITHUB_SHA') != controller_commit
                or os.environ.get('GITHUB_EVENT_NAME') != 'push'):
            raise ValueError('Unexpected controller producer')
    write(out / 'runner-provenance.json', {
        'acceptance': 'none', 'action': ACTION, 'proof_commit': PROOF,
        'controller_commit': controller_commit,
        'controller_files': {p: sha(controller_repo / p) for p in (CONTROLLER, WORKFLOW, HELPER)},
        'common_helpers': {p: sha(repo / p) for p in (*ci.CONFIGS, 'tools/lean/ci.py',
            'tools/lean/lean_gate.py')},
        'workflow': {key: os.environ.get(key) for key in ('GITHUB_REPOSITORY',
            'GITHUB_SHA', 'GITHUB_WORKFLOW_SHA', 'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT',
            'GITHUB_EVENT_NAME')},
        'owned_roots': OWNED, 'audit_roots': [PREFIX + 'Audit'],
        'memory_mib': 10000, 'jobs': 1, 'cold_project_compilation_permitted': False})


def no_owned_cache(repo):
    parent = repo / '.lake/build/lib/lean/JainFirst/Unconditional/ContinuationPreglueResidual'
    if parent.exists() and any(p.is_file() for p in parent.rglob('*')):
        raise ValueError('Owned output entered the inherited cache namespace')


def check(repo, state, out, ci, cache):
    cache.source_pin(repo)
    plan = modules(repo, ci)
    run = state / 'runs' / ('continuation-residual-39a2-' + PROOF)
    run.mkdir(parents=True, exist_ok=False)
    write(run / 'plan.json', plan)
    identity = ci.identity(repo)
    summary = {'schema': ci.SCHEMA, 'identity': identity, 'plan': plan,
        'started_unix': time.time(), 'status': 'running', 'acceptance': 'none'}
    write(run / 'summary.json', summary)
    write(out / 'active-run.json', {'run': str(run), 'proof_commit': PROOF})
    code = 1
    try:
        env = cache.common_environment(repo, state, ci)
        no_owned_cache(repo)
        command = ['lake', 'env', sys.executable, str(Path(__file__).resolve()),
            '--repo', str(repo), '--output', str(out), '_sources']
        code = ci.run_logged(command, repo, env, out / 'native-source-graph.log')
        if code:
            raise ValueError('Native inherited source qualification failed')
        command = ['lake', '--no-build', '--rehash', '--no-ansi', '--wfail', 'build',
            *['+' + module + ':olean' for module in cache.ROOTS]]
        code = ci.run_logged(command, repo, env, out / 'native-hydration.log')
        write(out / 'native-hydration.json', {'command': command, 'exit_code': code,
            'acceptance': 'none', 'project_compilation_permitted': False})
        if code != 0:
            raise ValueError('Incomplete native cache hydration: refusing any cold project build')
        no_owned_cache(repo)
        graph = json.loads((out / 'source-graph.json').read_text())['modules']
        for module, row in graph.items():
            if module.startswith(PREFIX) or sha(repo / row['source']) != row['source_sha256']:
                raise ValueError('Owned or changed inherited source')
            stem = repo / '.lake/build/lib/lean' / Path(*module.split('.'))
            if not all((stem.parent / (stem.name + ext)).is_file() for ext in cache.PARTS):
                raise ValueError('Incomplete inherited artifact companions: ' + module)
        write(out / 'inherited-coverage.json', {'qualified_modules': len(graph),
            'all_six_companions_present': True, 'owned_modules_present': False,
            'qualification': 'native source graph and Lake no-build rehash', 'acceptance': 'none'})
        # This is the unchanged common build's fresh-check invocation.  Lake's
        # environment supplies only inherited artifacts; strict_check excludes
        # every owned root, compiles each freshly, and removes borrowed bodies.
        command = ['lake', 'env', sys.executable, str(repo / 'tools/lean/ci.py'),
            '--repo', str(repo), '--state', str(state), '_strict',
            '--plan', str(run / 'plan.json'), '--run', str(run), '--memory-mib', '10000']
        code = ci.run_logged(command, repo, env, run / 'logs/fresh-driver.log')
        ci.check_sources(repo, plan)
        cache.source_pin(repo)
        if ci.identity(repo) != identity:
            raise ValueError('Compiler or common configuration changed during fresh checks')
        summary['status'] = 'strict-roots-passed-review-required' if code == 0 else 'failed'
        return code
    finally:
        if summary['status'] == 'running':
            summary['status'] = 'interrupted-or-invalidated'
            if code == 0:
                code = 1
        summary.update(finished_unix=time.time(),
            elapsed_seconds=time.time() - summary['started_unix'], exit_code=code)
        write(run / 'summary.json', summary)


def pack(repo, state, out, ci, controller_repo):
    plan = modules(repo, ci)
    run = state / 'runs' / ('continuation-residual-39a2-' + PROOF)
    files = {}
    stems = [Path(*module.split('.')) for module in OWNED]
    if run.is_dir():
        for path in sorted(run.rglob('*')):
            if not path.is_file():
                continue
            relative = path.relative_to(run)
            if relative.parts[0] == 'strict':
                suffix = path.relative_to(run / 'strict')
                if not any(suffix.parent == stem.parent and suffix.name.startswith(stem.name + '.')
                           for stem in stems):
                    continue
            elif relative.parts[0] != 'logs' and not (len(relative.parts) == 1 and path.suffix == '.json'):
                raise ValueError('Unexpected scoped evidence file: ' + str(relative))
            if path.is_symlink():
                raise ValueError('Scoped raw evidence may not contain symlinks')
            files['run/' + relative.as_posix()] = path
    for path in sorted(out.iterdir()):
        if path.is_file() and path.suffix in ('.json', '.log'):
            files['control/' + path.name] = path
    for module in OWNED:
        path = ci.module_source(repo, module)
        files['source/' + path.relative_to(repo).as_posix()] = path
    for name in (*ci.CONFIGS, 'tools/lean/ci.py', 'tools/lean/lean_gate.py', MANIFEST):
        files['source/' + name] = repo / name
    controller_commit = get(['git', 'rev-parse', 'HEAD'], controller_repo)
    for name in (CONTROLLER, WORKFLOW, HELPER):
        files['controller/' + name] = controller_repo / name
    for name, path in files.items():
        if name.startswith(('source/', 'controller/')):
            prefix, relative = name.split('/', 1)
            cwd, commit = (repo, PROOF) if prefix == 'source' else (controller_repo, controller_commit)
            committed = subprocess.check_output(['git', 'show', commit + ':' + relative], cwd=cwd)
            if hashlib.sha256(committed).hexdigest() != sha(path):
                raise ValueError('Exported source/control differs from pinned Git commit: ' + name)
    inventory = {name: {'sha256': sha(path), 'bytes': path.stat().st_size}
        for name, path in files.items()}
    uncompressed = sum(row['bytes'] for row in inventory.values())
    if uncompressed > 384 * 1024**2:
        raise ValueError('Owned raw evidence exceeds transport budget')
    manifest = {'schema': 'continuation-residual-scoped-raw-evidence-39a2/v1',
        'action': ACTION, 'proof_commit': PROOF, 'controller_commit': controller_commit,
        'owned_roots': OWNED, 'audit_roots': plan['audits'], 'files': inventory,
        'uncompressed_bytes': uncompressed, 'borrowed_dependency_files_included': False,
        'strict_results_present': (run / 'strict-results.json').is_file(),
        'borrowed_inventory_present': (run / 'strict-inherited.json').is_file(),
        'acceptance': 'raw-compiler-evidence-only-independent-axiom-and-original-contract-review-required'}
    packet = out / 'packet'
    packet.mkdir(exist_ok=True)
    write(packet / 'manifest.json', manifest)
    archive = packet / 'evidence.tar.gz'
    if archive.exists():
        raise ValueError('Refusing to overwrite an existing raw evidence archive')
    with tarfile.open(archive, 'w:gz', compresslevel=6) as tar:
        tar.add(packet / 'manifest.json', arcname='manifest.json', recursive=False)
        for name, path in files.items():
            tar.add(path, arcname=name, recursive=False)
            if sha(path) != inventory[name]['sha256']:
                raise ValueError('Evidence changed during serialization: ' + name)
    if archive.stat().st_size > 240 * 1024**2:
        raise ValueError('Owned raw evidence exceeds bounded artifact transport')
    (packet / 'evidence.sha256').write_text(sha(archive) + '  evidence.tar.gz\n')
    print(json.dumps({'archive': str(archive), 'sha256': sha(archive),
        'bytes': archive.stat().st_size, 'files': len(files), 'acceptance': 'none'}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('command', choices=['fetch', 'check', '_sources', 'pack'])
    args = parser.parse_args()
    repo, out = args.repo.resolve(), args.output.resolve()
    controller_repo = Path(__file__).resolve().parents[2]
    state = repo / '.lean-ci'
    state.mkdir(exist_ok=True); out.mkdir(parents=True, exist_ok=True)
    ci = load_module('common_ci', repo / 'tools/lean/ci.py')
    cache = load_module('reviewed_cache', controller_repo / HELPER)
    try:
        controls(repo, out, ci, cache, controller_repo)
        if args.command == 'fetch':
            cache.fetch(repo, state, out, ci)
        elif args.command == '_sources':
            cache.source_graph(repo, out, ci)
        elif args.command == 'check':
            return check(repo, state, out, ci, cache)
        else:
            pack(repo, state, out, ci, controller_repo)
        return 0
    except Exception:
        (out / ('control-error-' + args.command + '.log')).write_text(traceback.format_exc())
        raise


if __name__ == '__main__':
    sys.exit(main())
