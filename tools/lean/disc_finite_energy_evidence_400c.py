#!/usr/bin/env python3
"""Complete original bounded evidence for the fixed seven-root disc-energy check.

Uses the unmodified common native build and strict checker. This helper only
checks immutable inputs and transports their original receipts/logs/outputs.
It neither supplies proofs nor grants mathematical or blueprint acceptance.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tarfile

PROOF_SHA = '1cab1734f868db6d938a79276c9eccf927e6b823'
PROOF_TREE = 'a8fd967b13058b4a09dd5e3cfe213be5df1a8bdc'
REPOSITORY = 'gexahedron/unit-vector-flows-lean'
BRANCH = 'codex/disc-finite-energy-check-20261209-400c'
ACTION = 'face-pregluing--disc-coherent-finite-energy'
CONTRIBUTION = 'ci/lean/contributions/disc-finite-energy-20261209-400c.json'
WORKFLOW = '.github/workflows/disc-finite-energy-check-400c.yml'
HELPER = 'tools/lean/disc_finite_energy_evidence_400c.py'
CONTROL = 'ci/lean/checks/disc-finite-energy-400c.json'
BOOTSTRAP = 'tools/lean/disc_finite_energy_bootstrap_400c.py'
CONTROLS = (WORKFLOW, HELPER, CONTROL, BOOTSTRAP)
PREFIX = 'JainFirst.Unconditional.DiscFiniteEnergy.'
IMPLEMENTATIONS = tuple(PREFIX + s for s in (
    'OrdinaryCentre', 'OrdinaryGeometry', 'OrdinaryEnergy', 'Family', 'Consumer',
)) + ('JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroFiniteEnergy',)
AUDIT = PREFIX + 'Audit'
ROOTS = sorted((*IMPLEMENTATIONS, AUDIT))
PARTS = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
PINNED = {
    'lean-toolchain': '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a',
    'lakefile.toml': '112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d',
    'lake-manifest.json': '540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10',
    'tools/lean/ci.py': '8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be',
    'tools/lean/lean_gate.py': '83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e',
}
COMPILER_SHA256 = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'


def require(value, message):
    if not value:
        raise ValueError(message)


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def git(repo, *args, binary=False):
    result = subprocess.check_output(['git', *args], cwd=repo)
    return result if binary else result.decode().strip()


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')


def source_files():
    return [*(m.replace('.', '/') + '.lean' for m in ROOTS), CONTRIBUTION, *PINNED]


def frozen_file(repo, commit, relative):
    actual = digest(repo / relative)
    frozen = hashlib.sha256(git(repo, 'show', commit + ':' + relative, binary=True)).hexdigest()
    require(actual == frozen, 'Working file differs from frozen commit: ' + relative)
    return actual


def verify(repo, controller):
    require(git(repo, 'rev-parse', 'HEAD') == PROOF_SHA, 'Wrong proof commit')
    require(git(repo, 'rev-parse', 'HEAD^{tree}') == PROOF_TREE, 'Wrong proof tree')
    for relative, expected in PINNED.items():
        require(digest(repo / relative) == expected, 'Common build input changed: ' + relative)
    specification = read(repo / CONTRIBUTION)
    require(specification.get('action') == ACTION, 'Wrong contribution action')
    require(sorted(specification.get('roots', [])) == sorted(IMPLEMENTATIONS), 'Wrong implementation roots')
    require(specification.get('audits') == [AUDIT], 'Wrong exhaustive audit root')
    for relative in source_files():
        frozen_file(repo, PROOF_SHA, relative)
    control = read(controller / CONTROL)
    require(control.get('proof_commit') == PROOF_SHA and control.get('proof_tree') == PROOF_TREE,
            'Controller does not pin the reviewed proof')
    require(control.get('contribution') == CONTRIBUTION and control.get('action') == ACTION,
            'Controller scope changed')
    control_sha = git(controller, 'rev-parse', 'HEAD')
    for relative in CONTROLS:
        frozen_file(controller, control_sha, relative)
    if os.environ.get('GITHUB_ACTIONS') == 'true':
        require(os.environ.get('GITHUB_REPOSITORY') == REPOSITORY, 'Wrong producer repository')
        require(os.environ.get('GITHUB_EVENT_NAME') == 'push', 'Expected controller push event')
        require(os.environ.get('GITHUB_REF') == 'refs/heads/' + BRANCH, 'Wrong controller branch')
        require(os.environ.get('GITHUB_SHA') == control_sha, 'Executing controller SHA mismatch')
        require(os.environ.get('GITHUB_WORKFLOW_SHA') == control_sha, 'Executing workflow SHA mismatch')
        require(os.environ.get('GITHUB_WORKFLOW_REF') == REPOSITORY + '/' + WORKFLOW + '@refs/heads/' + BRANCH,
                'Executing workflow ref mismatch')
        require(os.environ.get('PROOF_SHA') == PROOF_SHA, 'Workflow proof pin mismatch')
    return specification, control_sha


def common_driver(repo):
    spec = importlib.util.spec_from_file_location('unchanged_jain_ci_400c', repo / 'tools/lean/ci.py')
    driver = importlib.util.module_from_spec(spec)
    require(spec.loader is not None, 'Cannot load the common checker')
    spec.loader.exec_module(driver)
    return driver


def validate_plan(repo, plan, ci):
    require(plan.get('schema') == ci.SCHEMA, 'Wrong common plan schema')
    require(plan.get('source_commit') == PROOF_SHA and plan.get('action') == ACTION, 'Wrong planned proof/action')
    require(plan.get('roots') == ROOTS and plan.get('audits') == [AUDIT], 'Fresh scope must contain exactly seven roots')
    require(plan.get('whole_project') is False, 'Unexpected whole-project build')
    require(plan.get('base') is None and plan.get('comparison_base') is None, 'Unexpected extra comparison scope')
    ci.check_sources(repo, plan)


def tracked_sources(repo, prefix=''):
    names = git(repo, 'ls-files', '-z', binary=True).decode().split('\0')
    return {prefix + name: digest(repo / name) for name in sorted(names)
            if name and (name.endswith('.lean') or Path(name).name in
                         ('lean-toolchain', 'lakefile.toml', 'lakefile.lean', 'lake-manifest.json'))
            and (repo / name).is_file()}


def input_snapshot(repo, controller, ci):
    identity = ci.identity(repo)
    require(identity['compiler_sha256'] == COMPILER_SHA256, 'Unexpected Lean compiler binary')
    require(identity['configuration'] == {n: PINNED[n] for n in ci.CONFIGS}, 'Compiler configuration changed')
    project = {name: digest(repo / name) for name in git(repo, 'ls-files', '-z', '--', 'JainFirst', 'JainFirst.lean', binary=True).decode().split('\0')
               if name and name.endswith('.lean') and (repo / name).is_file()}
    pins, packages = {}, {}
    for package in read(repo / 'lake-manifest.json')['packages']:
        directory = repo / '.lake/packages' / package['name']
        head = git(directory, 'rev-parse', 'HEAD')
        require(head == package['rev'], 'Dependency pin mismatch: ' + package['name'])
        # Source clones must still contain their fixed tracked versions. Build
        # outputs under .lake are ignored by this source-only comparison.
        subprocess.run(['git', 'diff', '--exit-code', '--', '*.lean', 'lean-toolchain',
                        'lakefile.toml', 'lakefile.lean', 'lake-manifest.json'], cwd=directory, check=True)
        pins[package['name']] = head
        packages.update(tracked_sources(directory, package['name'] + '/'))
    runtime = Path(ci.output(['lean', '--print-prefix'], repo))
    runtime_files = {str(p.relative_to(runtime)): digest(p) for p in sorted((runtime / 'lib').rglob('*'))
                     if p.is_file() and (any(str(p).endswith(s) for s in PARTS) or '.so' in p.name)}
    for name in ('bin/lean', 'bin/lake'):
        runtime_files[name] = digest(runtime / name)
    return {
        'schema': 'disc-finite-energy-immutable-inputs-400c/v1',
        'source_commit': PROOF_SHA, 'source_tree': PROOF_TREE,
        'controller_commit': git(controller, 'rev-parse', 'HEAD'),
        'identity': identity, 'compiler_sha256': identity['compiler_sha256'],
        'configuration_sha256': {name: digest(repo / name) for name in PINNED},
        'project_sources_sha256': project, 'package_commits': pins,
        'package_sources_sha256': packages, 'runtime_files_sha256': runtime_files,
        'controller_files_sha256': {name: digest(controller / name) for name in CONTROLS},
        'artifact_stability_policy': 'Incremental outputs may change. Per-root imported artifact stability is checked inside the unchanged common strict checker and recorded in strict-results.json and strict-inherited.json.',
    }


def portable_bootstrap(controller, state, ci, identity):
    outcome = os.environ.get('PORTABLE_RESTORE_OUTCOME')
    matched = os.environ.get('RESTORED_CACHE_KEY')
    require(outcome in ('success', 'skipped'), 'Portable restore did not complete or skip normally')
    if matched:
        require(outcome == 'skipped', 'Portable fallback unexpectedly ran after an Actions cache hit')
        require(not (state / 'portable-bootstrap-400c').exists(), 'Unexpected portable provenance after Actions cache hit')
        return {'outcome': 'skipped', 'actions_cache_matched_key': matched}, {}
    require(outcome == 'success', 'An empty Actions cache requires the pinned official checkpoint')
    spec = importlib.util.spec_from_file_location('fixed_disc_energy_bootstrap_400c', controller / BOOTSTRAP)
    bootstrap = importlib.util.module_from_spec(spec)
    require(spec.loader is not None, 'Cannot load the frozen checkpoint provenance checker')
    spec.loader.exec_module(bootstrap)
    directory = state / bootstrap.PROVENANCE_NAME
    receipt = bootstrap.read_saved_provenance(directory, identity, PROOF_SHA)
    return {
        'outcome': 'success', 'receipt': receipt, 'receipt_path': 'bootstrap/receipt.json',
        'original_records': ['bootstrap/' + name for name in bootstrap.PROVENANCE_FILES],
    }, {'bootstrap/' + name: directory / name for name in bootstrap.PROVENANCE_FILES}


def pack(repo, controller, state, ci, specification, control_sha):
    latest = read(state / 'latest.json')
    run = Path(latest['run']).resolve()
    require(run.parent == state / 'runs', 'Common run is outside its own state')
    plan, summary = read(run / 'plan.json'), read(run / 'summary.json')
    validate_plan(repo, plan, ci)
    require(summary['plan'] == plan, 'Common summary/plan disagree')
    require(summary['identity'] == ci.identity(repo), 'Compiler identity changed after common build')
    require(summary['identity']['compiler_sha256'] == COMPILER_SHA256, 'Wrong compiler in summary')
    stability = read(state / 'input-inventories/stability.json')
    passing = summary['status'] == 'strict-roots-passed-review-required'
    if passing:
        require(summary['exit_code'] == 0 and stability['stable'] is True, 'Passing build has unstable inputs')
        inherited = read(run / 'strict-inherited.json')
        require(inherited['inputs_stable'] is True and inherited['owned_roots'] == ROOTS,
                'Missing stable original inherited inventory')
        receipt = read(run / 'strict-results.json')
        require(receipt['audits'] == [AUDIT], 'Receipt audit root differs')
        rows = receipt['records']
        require(len(rows) == len(ROOTS) and {r['module'] for r in rows} == set(ROOTS),
                'Incomplete or duplicated fresh strict records')
        for row in rows:
            require(row['status'] == 'passed' and row['exit_code'] == 0 and row['inputs_stable'] is True,
                    'Failed or unstable owned record')
            require(row['compiler_sha256'] == COMPILER_SHA256, 'Owned compiler mismatch')
            require(row['source_sha256'] == digest(ci.module_source(repo, row['module'])), 'Owned source mismatch')
            require(row['log_sha256'] == digest(run / 'logs' / (row['module'] + '.log')), 'Owned log changed')
            stem = 'strict/' + row['module'].replace('.', '/')
            require(set(row['outputs_sha256']) == {stem + s for s in PARTS}, 'Missing owned output companions')
            for name, expected in row['outputs_sha256'].items():
                require(digest(run / name) == expected, 'Owned output bytes changed')
    portable, files = portable_bootstrap(controller, state, ci, summary['identity'])
    owned = {Path(m.replace('.', '/')) for m in ROOTS}
    for path in sorted(run.rglob('*')):
        require(not path.is_symlink(), 'Unexpected symlink in common run')
        if not path.is_file():
            continue
        relative = path.relative_to(run)
        if relative.parts[0] == 'strict':
            tail = path.relative_to(run / 'strict')
            if not any(tail.parent == stem.parent and tail.name.startswith(stem.name + '.') for stem in owned):
                continue
        elif relative.parts[0] != 'logs' and not (len(relative.parts) == 1 and path.suffix == '.json'):
            raise ValueError('Unexpected common run file: ' + str(relative))
        files['run/' + relative.as_posix()] = path
    for relative in source_files():
        frozen_file(repo, PROOF_SHA, relative)
        files['source/' + relative] = repo / relative
    for relative in CONTROLS:
        frozen_file(controller, control_sha, relative)
        files['controller/' + relative] = controller / relative
    for name in ('before.json', 'after.json', 'stability.json'):
        files['inputs/' + name] = state / 'input-inventories' / name
    inventory = {name: {'sha256': digest(path), 'bytes': path.stat().st_size} for name, path in files.items()}
    uncompressed = sum(row['bytes'] for row in inventory.values())
    require(uncompressed <= 384 * 1024**2, 'Original scoped evidence exceeds 384 MiB')
    manifest = {
        'schema': 'disc-finite-energy-scoped-evidence-400c/v1',
        'source_commit': PROOF_SHA, 'source_tree': PROOF_TREE, 'controller_commit': control_sha,
        'identity': summary['identity'], 'action': ACTION, 'owned_roots': ROOTS, 'audit_roots': [AUDIT],
        'build_status': summary['status'], 'strict_results_present': (run / 'strict-results.json').is_file(),
        'borrowed_inventory_present': (run / 'strict-inherited.json').is_file(),
        'borrowed_dependency_files_included': False,
        'producer': {name: os.environ.get(name) for name in (
            'GITHUB_REPOSITORY', 'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'GITHUB_EVENT_NAME',
            'GITHUB_SHA', 'GITHUB_REF', 'GITHUB_WORKFLOW', 'GITHUB_WORKFLOW_SHA', 'GITHUB_WORKFLOW_REF', 'PROOF_SHA')},
        'cache_provenance': {
            'abi_key': ci.abi_key(summary['identity']),
            'restored_actions_cache_key': os.environ.get('RESTORED_CACHE_KEY'),
            'planned_actions_cache_key': os.environ.get('PLANNED_CACHE_KEY'),
            'portable_bootstrap': portable,
            'restore_policy': 'Standard content-addressed Lake cache; native input/dependency checks precede seven fresh owned checks.'},
        'input_stability': {'before': 'inputs/before.json', 'after': 'inputs/after.json',
                            'report': 'inputs/stability.json', 'stable': stability['stable']},
        'dependency_qualification': {'native_build_log': 'run/logs/incremental.log',
            'fresh_inherited_inventory': 'run/strict-inherited.json',
            'per_root_inputs': 'run/strict-results.json',
            'policy': 'Original common receipts preserve exact imported companion hashes and their native before/after stability result.'},
        'files': inventory, 'uncompressed_bytes': uncompressed,
        'acceptance': 'compiler-evidence-only; independent exhaustive-axiom and original-contract review still required',
    }
    destination = state / 'owned-evidence-400c'
    destination.mkdir(exist_ok=True)
    write(destination / 'manifest.json', manifest)
    archive = destination / 'evidence.tar.gz'
    require(not archive.exists(), 'Refusing to overwrite an original evidence archive')
    with tarfile.open(archive, 'w:gz', compresslevel=6) as tar:
        tar.add(destination / 'manifest.json', arcname='manifest.json', recursive=False)
        for name, path in files.items():
            tar.add(path, arcname=name, recursive=False)
            require(digest(path) == inventory[name]['sha256'], 'Evidence changed during packaging: ' + name)
    require(archive.stat().st_size <= 128 * 1024**2, 'Original evidence exceeds 128 MiB transfer budget')
    (destination / 'evidence.sha256').write_text(digest(archive) + '  evidence.tar.gz\n')
    print(json.dumps({'archive': str(archive), 'sha256': digest(archive), 'bytes': archive.stat().st_size,
                      'build_status': summary['status'], 'files': len(files)}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['verify', 'plan', 'before', 'after', 'pack'])
    parser.add_argument('--repo', type=Path, default=Path.cwd())
    args = parser.parse_args()
    repo = args.repo.resolve()
    controller = Path(__file__).resolve().parents[2]
    state = repo / '.lean-ci'
    specification, control_sha = verify(repo, controller)
    if args.mode == 'verify':
        print(json.dumps({'status': 'frozen-proof-and-controller-verified', 'source_commit': PROOF_SHA,
                          'source_tree': PROOF_TREE, 'controller_commit': control_sha}))
        return
    ci = common_driver(repo)
    if args.mode == 'plan':
        validate_plan(repo, read(state / 'plan.json'), ci)
        print(json.dumps({'status': 'exact-seven-root-plan-verified', 'roots': ROOTS}))
    elif args.mode == 'before':
        write(state / 'input-inventories/before.json', input_snapshot(repo, controller, ci))
    elif args.mode == 'after':
        before = read(state / 'input-inventories/before.json')
        after = input_snapshot(repo, controller, ci)
        write(state / 'input-inventories/after.json', after)
        stable = before == after
        write(state / 'input-inventories/stability.json', {'stable': stable,
            'before_sha256': digest(state / 'input-inventories/before.json'),
            'after_sha256': digest(state / 'input-inventories/after.json'),
            'scope': 'Proof/controller/package source bytes and runtime remain fixed; dependency artifacts use original common per-root native checks.'})
        require(stable, 'Immutable inputs changed during the common build')
    else:
        pack(repo, controller, state, ci, specification, control_sha)


if __name__ == '__main__':
    main()
