#!/usr/bin/env python3
"""Pure controller boundary tests; no Lean, network, workflow or proof acceptance."""
import argparse
import ast
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--controller-root', required=True, type=Path)
parser.add_argument('--report', required=True, type=Path)
args = parser.parse_args()
ROOT = args.controller_root.resolve()
HELPER = ROOT / 'tools/lean/continuation_injectivity_ea06_staged.py'
WORKFLOW = ROOT / '.github/workflows/continuation-injectivity-ea06-staged.yml'
spec = importlib.util.spec_from_file_location('staged_review', HELPER)
s = importlib.util.module_from_spec(spec)
spec.loader.exec_module(s)
base = s.load_base()
results = []


def case(name, function):
    function()
    results.append({'name': name, 'status': 'passed'})


def rejects(function, exception=ValueError):
    try:
        function()
    except exception:
        return
    raise AssertionError('Expected rejection did not occur')


def syntax_and_pins():
    ast.parse(HELPER.read_text())
    assert s.MEMORY_MIB == 10000 and s.JOBS == 1
    assert len(base.OWNED) == 13 and len(base.EXTRA) == 7 and base.BASELINE_COUNT == 3082
    assert base.PROOF == '464dd537240853d278e3bb76c383ebbff0ecc14e'
    assert s.sha(ROOT / s.BASE_HELPER) == s.BASE_SHA
    assert s.sha(ROOT / s.BASE_WORKFLOW) == s.BASE_WORKFLOW_SHA


def original_graph_once():
    with tempfile.TemporaryDirectory() as directory:
        repo = Path(directory)
        out = repo / 'out'
        out.mkdir()
        compiler = repo / 'compiler'
        compiler.write_text('fixture, never executed')
        paths = {}
        for name in ('A', 'B', 'C'):
            paths[name] = repo / 'JainFirst' / (name + '.lean')
            paths[name].parent.mkdir(exist_ok=True)
            paths[name].write_text('-- ' + name)
        calls = []
        def get(command, cwd):
            assert command[:2] == [str(compiler), '--src-deps'] and cwd == repo
            calls.append(command[-1])
            return '\n'.join(str(paths[x]) for x in {'A': ['B', 'C'], 'B': ['C'], 'C': []}[Path(command[-1]).stem])
        with patch.object(base, 'OWNED', ['JainFirst.A']), patch.object(base, 'BASELINE_ROOT', 'JainFirst.B'), patch.object(base, 'get', get):
            graph = s.required_graph(base, repo, out, str(compiler))
            assert base.get is get
            assert len(calls) == 3 and len(set(calls)) == 3
            baseline = s.baseline_closure(base, graph)
            assert set(baseline) == {'JainFirst.B', 'JainFirst.C'} and len(calls) == 3
            assert baseline['JainFirst.B'] is graph['JainFirst.B']
            del graph['JainFirst.C']
            rejects(lambda: s.baseline_closure(base, graph))


def source_mutation_rejected():
    with tempfile.TemporaryDirectory() as directory:
        repo = Path(directory)
        out = repo / 'out'
        out.mkdir()
        source = repo / 'JainFirst/A.lean'
        source.parent.mkdir()
        source.write_text('before')
        compiler = repo / 'compiler'
        compiler.write_text('fixture')
        def get(command, cwd):
            source.write_text('changed during query')
            return ''
        with patch.object(base, 'OWNED', ['JainFirst.A']), patch.object(base, 'get', get):
            rejects(lambda: s.required_graph(base, repo, out, str(compiler)))
            assert base.get is get


def capture_complete_and_exit_preserved():
    with tempfile.TemporaryDirectory() as directory:
        repo = Path(directory)
        log = repo / 'complete.log'
        command = [sys.executable, '-c', "import sys; sys.stdout.write('x' * 2000000 + '\\n'); print('::notice title=ea06 validation progress::fixture'); sys.exit(7)"]
        console = io.StringIO()
        with contextlib.redirect_stdout(console):
            code = s.captured(command, repo, os.environ.copy(), log, 'test', relay=True)
        assert code == 7
        raw = log.read_bytes()
        assert b'x' * 2000000 + b'\n' in raw
        assert 'fixture' in console.getvalue() and len(console.getvalue()) < 5000


def checkpoints_immutable_allowlisted_and_lossless():
    with tempfile.TemporaryDirectory() as directory:
        repo = Path(directory) / 'repo'
        repo.mkdir()
        out = Path(directory) / 'export'
        out.mkdir()
        (out / 'identity.json').write_text('{}\n')
        (out / 'unexpected.json').write_text('{"secret":"must not be included"}')
        (out / 'runtime.tar.gz').write_bytes(b'not an allowed raw input')
        (out / 'packet').mkdir()
        (out / 'packet/old.json').write_text('{}')
        with patch.object(base, 'get', return_value='a' * 40):
            s.checkpoint(base, repo, out, 'setup')
            rejects(lambda: s.checkpoint(base, repo, out, 'setup'), FileExistsError)
        packet = out.parent / 'export-progress/setup/packet'
        manifest = json.loads((packet / 'manifest.json').read_text())
        assert 'control/identity.json' in manifest['files']
        assert not any('unexpected' in name or 'runtime.tar.gz' in name or 'old.json' in name for name in manifest['files'])
        with tarfile.open(packet / 'evidence.tar.gz') as archive:
            embedded = json.load(archive.extractfile('control/staged-controller-source.json'))
            for name in (s.HELPER, s.WORKFLOW):
                row = embedded['files'][name]
                actual = archive.extractfile(row['packet_member']).read()
                assert actual == (ROOT / name).read_bytes() == row['text'].encode('utf-8')
                assert hashlib.sha256(actual).hexdigest() == row['sha256']


def symlink_checkpoint_rejected():
    with tempfile.TemporaryDirectory() as directory:
        repo, out = Path(directory) / 'repo', Path(directory) / 'export'
        repo.mkdir(); out.mkdir()
        target = Path(directory) / 'outside.json'
        target.write_text('{}')
        (out / 'identity.json').symlink_to(target)
        rejects(lambda: s.checkpoint(base, repo, out, 'setup'))


def stage_binding_mutations_rejected():
    with tempfile.TemporaryDirectory() as directory:
        repo, out = Path(directory) / 'repo', Path(directory) / 'out'
        repo.mkdir(); out.mkdir()
        run = s.run_path(base, repo)
        run.mkdir(parents=True)
        for path, value in ((out / 'source-graph.json', {'modules': {}}), (out / 'runtime-qualification.json', {}), (run / 'plan.json', {})):
            s.once(path, value)
        binding = {'proof_commit': base.PROOF, 'controller_files': {'fixed': 'hash'},
            'run_id': os.environ.get('GITHUB_RUN_ID'), 'run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
            'repo': str(repo), 'output': str(out), 'memory_mib': 10000, 'jobs': 1,
            'stage_environment': s.stage_environment(), 'owned_roots': base.OWNED, 'prerequisites': base.EXTRA,
            'runtime_qualification_sha256': s.sha(out / 'runtime-qualification.json'),
            'source_graph_sha256': s.sha(out / 'source-graph.json'), 'plan_sha256': s.sha(run / 'plan.json')}
        s.once(out / 'staged-binding.json', binding)
        with patch.object(s, 'controller_files', return_value={'fixed': 'hash'}), patch.object(base, 'source_pin'), patch.object(base, 'check_sources'):
            s.check_binding(base, repo, out)
            for key, value in (('proof_commit', 'b' * 40), ('owned_roots', base.OWNED[:-1]), ('prerequisites', []),
                    ('stage_environment', {}), ('memory_mib', 6000), ('source_graph_sha256', 'bad'),
                    ('plan_sha256', 'bad'), ('runtime_qualification_sha256', 'bad'), ('controller_files', {})):
                changed = dict(binding); changed[key] = value
                s.update(out / 'staged-binding.json', changed)
                rejects(lambda: s.check_binding(base, repo, out))
            s.update(out / 'staged-binding.json', binding)
            s.check_binding(base, repo, out)


def workflow_scope_and_order():
    import yaml
    workflow = yaml.load(WORKFLOW.read_text(), Loader=yaml.BaseLoader)
    assert workflow['on'] == {'push': {'branches': [base.BRANCH], 'paths': [s.WORKFLOW, s.HELPER]}}
    assert workflow['permissions'] == {'contents': 'read', 'actions': 'read'}
    steps = workflow['jobs']['strict']['steps']
    assert steps[0]['with']['ref'] == '${{ github.sha }}'
    assert steps[1]['with']['ref'] == base.PROOF
    calls = [line.strip() for step in steps for line in step.get('run', '').splitlines()
             if s.HELPER in line and ' checkpoint ' not in line]
    assert [line.rsplit(' export ', 1)[-1] for line in calls] == ['admit', 'hydrate',
        *('prerequisite --index ' + str(i) for i in range(1, 8)), 'strict']
    uploads = [step['with'] for step in steps if step.get('uses') == 'actions/upload-artifact@v4']
    assert len(uploads) == 11 and len({row['name'] for row in uploads}) == 11
    assert all(row['path'].startswith('export-progress/') and row['path'].endswith('/packet/*') for row in uploads)
    assert uploads[-1]['name'] == 'continuation-injectivity-ea06-staged-raw-${{ github.run_id }}-${{ github.run_attempt }}'


for name, function in (
    ('syntax_and_original_authority_pins', syntax_and_pins),
    ('original_graph_once_and_baseline_subclosure', original_graph_once),
    ('source_mutation_during_compiler_query_rejected', source_mutation_rejected),
    ('full_output_capture_nonzero_exit_bounded_console', capture_complete_and_exit_preserved),
    ('immutable_allowlisted_lossless_raw_checkpoint', checkpoints_immutable_allowlisted_and_lossless),
    ('checkpoint_symlink_rejected', symlink_checkpoint_rejected),
    ('stage_source_controller_runtime_environment_mutations_rejected', stage_binding_mutations_rejected),
    ('workflow_scope_order_and_unique_artifact_names', workflow_scope_and_order)):
    case(name, function)

receipt = {'schema': 'ea06-staged-controller-pure-boundaries/v1', 'acceptance': 'controller-boundary-tests-only-no-Lean-or-artifact-acceptance',
    'source_sha256': {s.HELPER: s.sha(HELPER), s.WORKFLOW: s.sha(WORKFLOW)},
    'test_harness_sha256': s.sha(Path(__file__).resolve()),
    'tests': results, 'network_calls': 0, 'lean_executions': 0, 'workflow_dispatches': 0}
destination = args.report.resolve()
destination.parent.mkdir(parents=True, exist_ok=True)
destination.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
print(json.dumps(receipt, indent=2, sort_keys=True))
