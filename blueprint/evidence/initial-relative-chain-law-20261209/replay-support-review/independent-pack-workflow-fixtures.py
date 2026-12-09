"""Synthetic packaging boundary fixtures only: no Lean, dependency namespace, network or acceptance."""
import ast
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import types

REPO = Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean')
PACKER = REPO / 'tools/lean/initial_relative_chain_pack_20261209.py'
WORKFLOW = REPO / '.github/workflows/initial-relative-chain-replay-20261209.yml'
RECEIPT = Path('/private/tmp/initial-relative-chain-pack-boundary-fixtures-20261209.json')
CONTRIBUTION = Path('ci/lean/contributions/initial-relative-chain-law-20261209.json')
IMPLEMENTATION = 'JainFirst.Pairwise.NativeAllStageRetainedConservation'
AUDIT = 'JainFirst.Unconditional.InitialRelativeChainLaw.Audit'
ROOTS = sorted([IMPLEMENTATION, AUDIT])
ACTION = 'ordinary-low-dimensional-compactification--initial-local-relative-law'
PARTS = {'.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value) + '\n')


def git(repo, *args):
    return subprocess.check_output(['git', *args], cwd=repo, stderr=subprocess.STDOUT).decode().strip()


original_hashes = {str(PACKER): sha(PACKER), str(WORKFLOW): sha(WORKFLOW)}
code = PACKER.read_text()
ast.parse(code, filename=str(PACKER))
compiled = compile(code, str(PACKER), 'exec')
packer = types.ModuleType('initial_relative_chain_fixture_packer')
exec(compiled, packer.__dict__)
assert packer.OWNERS == set(ROOTS) and packer.PARTS == PARTS
assert packer.IMPLEMENTATION == IMPLEMENTATION and packer.AUDIT == AUDIT
parsed = json.loads(subprocess.check_output([
    'ruby', '-r', 'yaml', '-r', 'json', '-e',
    'puts JSON.generate(YAML.load_file(ARGV[0]))', str(WORKFLOW)], text=True))
steps = parsed['jobs']['fresh-owned-roots']['steps']
for step in steps:
    if 'run' in step:
        syntax = subprocess.run(['bash', '-n'], input=step['run'], text=True, capture_output=True)
        assert syntax.returncode == 0, (step.get('name'), syntax.stderr)
assert parsed['permissions'] == {'contents': 'read', 'actions': 'read'}
assert parsed['jobs']['fresh-owned-roots']['env']['CONTRIBUTION'] == str(CONTRIBUTION)
checks = [{'name': 'static-python-yaml-bash', 'result': 'PASS',
           'python_ast_and_compile': True, 'run_bodies': sum('run' in x for x in steps),
           'worktree_pycache_written': False}]

with tempfile.TemporaryDirectory(prefix='initial-relative-chain-pack-boundaries-', dir='/private/tmp') as temporary:
    root = Path(temporary).resolve()
    target = root / 'repo'
    target.mkdir()
    specification = {'action': ACTION, 'roots': [IMPLEMENTATION], 'audits': [AUDIT]}
    fixture_names = [m.replace('.', '/') + '.lean' for m in ROOTS] + list(packer.CONFIGS) + [
        'tools/lean/initial_relative_chain_replay_20261209.py',
        'tools/lean/initial_relative_chain_pack_20261209.py', 'tools/lean/ci.py',
        'tools/lean/lean_gate.py', '.github/workflows/initial-relative-chain-replay-20261209.yml',
        str(CONTRIBUTION)]
    for name in fixture_names:
        path = target / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if name == 'tools/lean/initial_relative_chain_pack_20261209.py':
            path.write_bytes(PACKER.read_bytes())
        elif name == '.github/workflows/initial-relative-chain-replay-20261209.yml':
            path.write_bytes(WORKFLOW.read_bytes())
        elif name == str(CONTRIBUTION):
            write(path, specification)
        elif name.endswith('.json'):
            path.write_text('{}\n')
        elif name.endswith('.py'):
            path.write_text('raise RuntimeError("SYNTHETIC FIXTURE: this helper must never execute")\n')
        else:
            path.write_text('SYNTHETIC PACKAGING FIXTURE ONLY; not a mathematical or compiler input\n')
    git(target, 'init', '-q')
    git(target, 'add', '.')
    git(target, '-c', 'user.name=Boundary fixture', '-c', 'user.email=fixture@example.invalid',
        'commit', '-qm', 'synthetic exact-source packaging fixture')
    source = git(target, 'rev-parse', 'HEAD')

    def seed(case, status=None, passed=None, failed_audit=False):
        state = root / ('state-' + case)
        state.mkdir()
        output = root / ('output-' + case)
        if status is None:
            return state, output, None
        run = state / 'runs/one'
        run.mkdir(parents=True)
        plan = {'source_commit': source, 'roots': ROOTS, 'audits': [AUDIT]}
        summary = {'plan': plan, 'identity': {'configuration': {p: sha(target / p) for p in packer.CONFIGS},
                                             'compiler_sha256': '0' * 64},
                   'status': status, 'exit_code': 0 if status == 'strict-roots-passed-review-required' else 1}
        write(run / 'plan.json', plan)
        write(run / 'summary.json', summary)
        write(state / 'latest.json', {'run': str(run), 'status': status})
        records = []
        for module in passed or []:
            outputs = {}
            for suffix in PARTS:
                relative = 'strict/' + module.replace('.', '/') + suffix
                path = run / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(('SYNTHETIC NON-COMPILER OUTPUT ' + module + suffix).encode())
                outputs[relative] = sha(path)
            log = run / 'logs' / (module + '.log')
            log.parent.mkdir(exist_ok=True)
            log.write_bytes(b'')
            records.append({'module': module, 'status': 'passed', 'exit_code': 0,
                            'inputs_stable': True, 'compiler_command': ['synthetic-only', '-DwarningAsError=true'],
                            'source_sha256': sha(target / (module.replace('.', '/') + '.lean')),
                            'compiler_sha256': '0' * 64, 'outputs_sha256': outputs, 'log_sha256': sha(log)})
        if failed_audit:
            records.append({'module': AUDIT, 'status': 'failed', 'exit_code': 1})
        write(run / 'strict-results.json', {'records': records, 'audits': [AUDIT]})
        return state, output, run

    def package(state, output):
        with contextlib.redirect_stdout(io.StringIO()):
            packer.package(target, state, output, source, CONTRIBUTION)
        manifest = json.loads((output / 'manifest.json').read_text())
        with tarfile.open(output / 'evidence.tar.gz', 'r:gz') as archive:
            names = archive.getnames()
            assert set(names) == {'manifest.json'} | set(manifest['files'])
        assert not manifest['borrowed_dependency_files_included']
        assert not manifest['raw_provider_archives_included']
        assert not manifest['lake_incremental_claim']
        return manifest

    def reject(name, state, output, expected):
        try:
            package(state, output)
        except (ValueError, KeyError) as error:
            assert expected in str(error), (name, expected, str(error))
            checks.append({'name': name, 'result': 'PASS', 'rejected': str(error)})
        else:
            raise AssertionError('Boundary incorrectly accepted: ' + name)

    state, output, _ = seed('unstarted')
    m = package(state, output)
    assert m['build_status'] == 'check-not-started' and m['remaining_failing_roots'] == ROOTS
    checks.append({'name': 'unstarted-two-roots', 'result': 'PASS'})

    state, output, _ = seed('prepare-failure')
    write(state / 'failure-prepare.json', {'source_commit': source, 'mathematical_acceptance': False,
          'status': 'failed-or-interrupted', 'operation': 'prepare', 'exception': 'ValueError'})
    support = state / 'qualification/support/never-execute.py'
    support.parent.mkdir(parents=True)
    support.write_text('raise RuntimeError("packaging must treat this as data")\n')
    (state / 'downloads').mkdir()
    (state / 'downloads/forbidden.zip').write_bytes(b'raw ZIP must be omitted')
    (state / 'borrowed').mkdir()
    (state / 'borrowed/forbidden.olean').write_bytes(b'borrowed output must be omitted')
    m = package(state, output)
    assert m['build_status'] == 'failed-or-interrupted' and m['remaining_failing_roots'] == ROOTS
    assert 'qualification/support/never-execute.py' in m['files']
    assert all(not x.startswith(('downloads/', 'borrowed/')) for x in m['files'])
    checks.append({'name': 'prepare-failure-and-data-only-support', 'result': 'PASS'})

    state, output, run = seed('mixed-prefix-success', 'strict-roots-passed-review-required', ROOTS)
    for relative in ['strict/JainFirst/Pairwise/NativeAllStageRetainedConservationExtra.olean',
                     'strict/JainFirst/Pairwise/NativeAllStageRetainedConservationAudit.olean',
                     'strict/JainFirst/Unconditional/InitialRelativeChainLaw/AuditExtra.olean',
                     'strict/JainFirst/Unconditional/InitialRelativeChainLaw/Audit.olean.old',
                     'strict/JainFirst/Other/Inherited.olean']:
        p = run / relative
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(b'OLD/BORROWED/NEIGHBOUR OUTPUT: MUST NOT BE INCLUDED')
    m = package(state, output)
    owned = [p for p in m['files'] if p.startswith('run/strict/')]
    expected = {'run/strict/' + module.replace('.', '/') + part for module in ROOTS for part in PARTS}
    assert len(owned) == 12 and set(owned) == expected and not m['remaining_failing_roots']
    assert m['successful_fresh_roots'] == ROOTS and m['build_status'] == 'strict-roots-passed-review-required'
    checks.append({'name': 'mixed-owner-prefixes-exact-twelve-parts-no-old-borrowed-neighbours', 'result': 'PASS', 'owned_parts': 12})

    for case, status, failed_audit in [('partial-running', 'running', False), ('partial-failed-audit', 'failed', True)]:
        state, output, _ = seed(case, status, [IMPLEMENTATION], failed_audit)
        m = package(state, output)
        assert m['remaining_failing_roots'] == [AUDIT] and m['successful_fresh_roots'] == [IMPLEMENTATION]
        assert m['build_status'] == ('interrupted-with-unclosed-summary' if status == 'running' else 'failed')
        checks.append({'name': case, 'result': 'PASS', 'remaining_root': AUDIT})

    state, output, _ = seed('late-invalidation', 'strict-roots-passed-review-required', ROOTS)
    write(state / 'failure-check.json', {'source_commit': source, 'mathematical_acceptance': False,
          'operation': 'check', 'status': 'failed-or-interrupted', 'exception': 'ValueError'})
    m = package(state, output)
    assert m['build_status'] == 'invalidated-after-fresh-checks'
    assert m['recorded_run_status'] == 'strict-roots-passed-review-required'
    assert m['successful_fresh_roots'] == ROOTS and not m['fresh_run_not_invalidated']
    assert len(m['recorded_failures']) == 1
    checks.append({'name': 'late-failure-overrides-overall-success-only', 'result': 'PASS'})

    state, output, _ = seed('incomplete-success', 'strict-roots-passed-review-required', [IMPLEMENTATION])
    reject('incomplete-success-summary', state, output, 'Success summary omits')

    state, output, run = seed('symlink-owned-output', 'strict-roots-passed-review-required', ROOTS)
    part = run / ('strict/' + IMPLEMENTATION.replace('.', '/') + '.olean')
    part.unlink()
    part.symlink_to(run / ('strict/' + AUDIT.replace('.', '/') + '.olean'))
    reject('owned-output-symlink', state, output, 'Missing/linked input')

    state, output, _ = seed('symlink-qualification')
    directory = state / 'qualification'
    directory.mkdir()
    (directory / 'linked.json').symlink_to(target / 'lake-manifest.json')
    reject('qualification-symlink', state, output, 'Linked qualification input')

    state, output, _ = seed('edited-source')
    owned_source = target / (IMPLEMENTATION.replace('.', '/') + '.lean')
    before = owned_source.read_bytes()
    owned_source.write_bytes(before + b'UNCOMMITTED CHANGE\n')
    reject('source-blob-change', state, output, 'Source blob changed')
    owned_source.write_bytes(before)

    state, output, _ = seed('moved-head')
    git(target, '-c', 'user.name=Boundary fixture', '-c', 'user.email=fixture@example.invalid',
        'commit', '--allow-empty', '-qm', 'synthetic moved head')
    reject('moved-source-commit', state, output, 'Source checkout moved')
    git(target, 'reset', '--hard', source)

    state, output, _ = seed('wrong-contribution')
    write(target / CONTRIBUTION, specification | {'roots': [AUDIT], 'audits': [IMPLEMENTATION]})
    reject('wrong-implementation-audit-scope', state, output, 'Wrong owned scope')
    write(target / CONTRIBUTION, specification)

    state, output, run = seed('out-of-scope-receipt', 'failed', ROOTS)
    p = run / 'strict-results.json'
    receipt = json.loads(p.read_text())
    receipt['records'][1]['module'] = 'JainFirst.Pairwise.NativeAllStageRetainedConservationExtra'
    write(p, receipt)
    reject('out-of-scope-owner-prefix-receipt', state, output, 'Unexpected fresh root')

    state, output, _ = seed('forbidden-qualified-payload')
    p = state / 'qualification/forbidden.olean'
    p.parent.mkdir()
    p.write_bytes(b'borrowed compiled output')
    reject('qualified-binary-payload', state, output, 'Non-metadata qualification payload')

    state, output, _ = seed('oversized-metadata')
    p = state / 'qualification/too-large.json'
    p.parent.mkdir()
    with p.open('wb') as stream:
        stream.truncate(packer.RAW_LIMIT + 1)
    reject('oversized-metadata-before-hashing', state, output, '512MiB uncompressed bound')

assert {str(PACKER): sha(PACKER), str(WORKFLOW): sha(WORKFLOW)} == original_hashes, 'Reviewed worktree files changed during fixtures'
receipt = {
    'schema': 'initial-relative-chain-independent-packaging-boundaries-20261209/v1',
    'reviewer': '/root/build_basis/checkpoint_infra_review',
    'decision': 'PASS', 'checks': checks, 'check_count': len(checks),
    'reviewed_source_sha256': original_hashes,
    'fixture_script_path': str(Path(__file__).resolve()),
    'fixture_script_sha256': sha(Path(__file__)),
    'scope': 'Pure synthetic miniature-Git packaging boundary fixtures only; no Lean compilation, dependency cache, downloads, source edits or mathematical acceptance.',
    'excluded': ['No real .lake access or mutation', 'No real replay-helper execution',
                 'No compiler or axiom acceptance', 'No worktree file or pycache writes',
                 'No commit or push to a project repository'],
    'synthetic_owned_roots': ROOTS,
    'synthetic_owned_output_parts': 12,
}
RECEIPT.write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
print(json.dumps(receipt, sort_keys=True))
