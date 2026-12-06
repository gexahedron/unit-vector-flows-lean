#!/usr/bin/env python3
"""Synthetic tests only: no builder import, CI guard impersonation, or compiler.

Function definitions are loaded from the candidate AST into temporary filesystem
fixtures. The scheduler uses deterministic fake futures; subprocess.run is always
a fake compiler-result function. All active CI/worktree paths remain untouched.
"""
import ast
import base64
import concurrent.futures
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
import math
import pathlib
import re
import tempfile
import time
import types
import unittest

ROOT = pathlib.Path(__file__).parent
SCRIPTS = ROOT / '.github/scripts/base-conservation'
SOURCE = (SCRIPTS / 'lean_build.py').read_text()
TREE = ast.parse(SOURCE)
FUNCTIONS = ast.Module(body=[node for node in TREE.body if isinstance(node, ast.FunctionDef)], type_ignores=[])
CONSTANT_NAMES = {'MEMORY_RETRY_SCHEMA', 'MEMORY_RETRY_MIB', 'MEMORY_RETRY_AVAILABLE_MIB',
                  'MEMORY_FAILURE_LOG', 'MAX_RETRY_RECEIPT_BYTES', 'MAX_RETRY_LOG_BYTES', 'ISOLATED_MODULES'}
OWNED = set(json.loads((SCRIPTS / 'expected-sources.json').read_text())['targets'])


def test_constant(node):
    if isinstance(node, ast.Name) and node.id == 'OWNED_STRICT_MODULES':
        return OWNED
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        return test_constant(node.left) | test_constant(node.right)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
        left, right = test_constant(node.left), test_constant(node.right)
        assert type(left) is int and type(right) is int
        return left * right
    return ast.literal_eval(node)


CONSTANTS = {node.targets[0].id: test_constant(node.value) for node in TREE.body
             if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
             and node.targets[0].id in CONSTANT_NAMES}
IDENTITY = {'GITHUB_RUN_ID': '12345', 'GITHUB_RUN_ATTEMPT': '1',
            'GITHUB_SHA': 'a' * 40, 'CONSERVATION_CI_WORKFLOW_SHA': 'a' * 40}
DETAILS = []


class Fixture:
    def __init__(self, names=('JainFirst.SyntheticA',), replay=False):
        self.tmp = tempfile.TemporaryDirectory()
        self.base = pathlib.Path(self.tmp.name)
        self.repo = self.base / 'repo'
        self.repo.mkdir()
        self.logs = self.base / 'build/logs'
        self.receipts = self.base / 'build/receipts'
        self.logs.mkdir(parents=True)
        self.receipts.mkdir()
        self.lean = self.base / 'fake-lean-never-executed'
        self.lean.write_bytes(b'synthetic compiler identity only')
        self.configs = [self.repo / p for p in ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml')]
        for path in self.configs:
            path.write_text('synthetic configuration ' + path.name)
        self.nodes = {}
        for name in names:
            source = self.repo.joinpath(*name.split('.')).with_suffix('.lean')
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text('synthetic source; never sent to any compiler')
            output = self.repo.joinpath('.lake/build/lib/lean', *name.split('.')).with_suffix('.olean')
            self.nodes[name] = {'source': source, 'root': self.repo, 'output': output, 'imports': []}
        self.available = 14000
        self.events = []
        self.behavior = {}
        self.after_compile = None
        self.requires_replay = replay
        namespace = {'__name__': 'synthetic_builder_functions', 'base64': base64,
                     'concurrent': concurrent, 'hashlib': hashlib, 'json': json, 'math': math,
                     'pathlib': pathlib, 're': re, 'time': time,
                     'os': types.SimpleNamespace(environ=IDENTITY),
                     'subprocess': types.SimpleNamespace(run=self.fake_compile, PIPE=-1, STDOUT=-2),
                     'BASE': self.base, 'REPO': self.repo, 'LEAN': self.lean,
                     'LOGS': self.logs, 'RECEIPTS': self.receipts, 'CONFIGS': self.configs,
                     'ENV': {'TEST_COMPILER_ENVIRONMENT': 'unchanged'},
                     'COMPILER_SHA': hashlib.sha256(self.lean.read_bytes()).hexdigest(),
                     'OWNED_STRICT_MODULES': OWNED, '_SOURCE_REPLAY_AFFECTED': set(),
                     '_SOURCE_REPLAY_NODES': self.nodes, **CONSTANTS}
        exec(compile(FUNCTIONS, str(SCRIPTS / 'lean_build.py') + ':functions-only', 'exec'), namespace)
        self.ns = namespace
        namespace.update(closure=lambda targets: self.nodes, configure_source_replay=self.configure,
                         source_replay_required=lambda name: self.requires_replay,
                         transitive_source_certificate=self.certificate, snapshot=self.snapshot,
                         pinned_external=lambda name, node: False,
                         memory_available_mib=lambda: self.available, link_shared_external=lambda: 0)
        spec = importlib.util.spec_from_file_location('synthetic_offline_verifier', SCRIPTS / 'verify_candidate_evidence.py')
        self.verifier = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.verifier)
        self.verifier.BASE = str(self.base)
        self.verifier.REPO = str(self.repo)
        self.verifier.LEAN = str(self.lean)
        self.verifier.BINARY_SHA = namespace['COMPILER_SHA']

    def close(self):
        self.tmp.cleanup()

    def configure(self, nodes):
        affected = set(nodes) if self.requires_replay else set()
        self.ns['_SOURCE_REPLAY_AFFECTED'] = affected
        return affected

    def certificate(self, name):
        return {'schema': 'recursive-source-dag-sha256-v1', 'module': name,
                'sha256': hashlib.sha256(self.nodes[name]['source'].read_bytes()).hexdigest(), 'source_modules': 1}

    def snapshot(self, node):
        return {str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in [node['source'], *self.configs]}

    def fake_compile(self, command, **kwargs):
        name = next(name for name, node in self.nodes.items() if str(node['source']) == command[-1])
        budget = int(command[2][2:])
        self.events.append(('compile', name, budget))
        behavior = self.behavior.get((name, budget), 'success')
        if behavior == 'memory':
            result = types.SimpleNamespace(returncode=-6, stdout=CONSTANTS['MEMORY_FAILURE_LOG'] + b'\n')
        elif behavior == 'other':
            result = types.SimpleNamespace(returncode=1, stdout=b'synthetic elaboration failure\n')
        else:
            for path in self.ns['outputs'](self.nodes[name]['output']):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(('synthetic output ' + name + str(path.suffixes)).encode())
            result = types.SimpleNamespace(returncode=0, stdout=b'')
        if self.after_compile is not None:
            self.after_compile(name, budget)
        return result

    def read(self, name):
        return json.loads((self.receipts / (name + '.json')).read_text())

    def complete_retry(self, name=None):
        name = name or next(iter(self.nodes))
        start = time.time()
        self.behavior[(name, self.ns['module_memory_mib'](name))] = 'memory'
        self.assertion = self.ns['build_one'](name, self.nodes[name], False)
        assert self.assertion[0] is False
        request = self.ns['memory_retry_request'](name, self.nodes[name], False, start)
        request = self.ns['admit_memory_retry'](name, self.nodes[name], request, 0)
        ok, message = self.ns['build_one'](name, self.nodes[name], False, request)
        assert ok, message
        return name, self.read(name)

    def offline_check(self, name, q, forced=False, strict=False):
        node = self.nodes[name]
        dag_node = {key: str(node[key]) for key in ('source', 'root', 'output')}
        dag_node.update(source_sha256=self.ns['sha'](node['source']), imports=[], package_options=[])
        dag = {'modules': {name: dag_node}, 'root_configuration': {
                   str(path): self.ns['sha'](path) for path in self.configs}, 'package_configuration': {str(self.repo): {}}}
        inventory = {name: {'artifacts': {part: {'path': str(path), 'sha256': self.ns['sha'](path),
                                               'bytes': path.stat().st_size}
                    for part, path in zip(self.verifier.PARTS, self.ns['outputs'](node['output']))}}}
        run = {'started_unix_time': q['ciExecution']['started_unix_time'] - 1,
               'finished_unix_time': time.time() + 1}
        certs = {name: self.certificate(name)} if self.requires_replay else {}
        return self.verifier.check_receipt(name, q, dag, inventory, {name} if strict else set(),
                                          {name} if forced else set(), certs, run, IDENTITY)

    def mutate_first(self, q, change, log=None):
        q = copy.deepcopy(q)
        envelope = q['memoryRetry']
        first = json.loads(base64.b64decode(envelope['failed_receipt_b64']))
        change(first)
        if log is not None:
            digest = hashlib.sha256(log).hexdigest()
            first['log_sha256'] = digest
            envelope.update(failed_log_b64=base64.b64encode(log).decode(), failed_log_sha256=digest)
        raw = (json.dumps(first, indent=2) + '\n').encode()
        digest = hashlib.sha256(raw).hexdigest()
        envelope.update(failed_receipt_b64=base64.b64encode(raw).decode(), failed_receipt_sha256=digest,
                        failed_ci=copy.deepcopy(first['ciExecution']))
        stem = str(self.receipts / 'history' / (first['module'] + '.' + digest))
        envelope['history'] = {'receipt': {'path': stem + '.json', 'sha256': digest},
                               'log': {'path': stem + '.log', 'sha256': envelope['failed_log_sha256']}}
        return q


class FakeFuture:
    def __init__(self, executor, function, args):
        self.executor, self.function, self.args = executor, function, args
        self.module = args[0]
        self.retry = len(args) == 4

    def result(self):
        try:
            return self.function(*self.args)
        finally:
            self.executor.active.remove(self)


class FakePool:
    def __init__(self, harness, max_workers):
        self.harness, self.active = harness, set()

    def __enter__(self):
        return self

    def __exit__(self, *args):
        assert not self.active, 'Scheduler failed to drain workers'

    def submit(self, function, *args):
        retry = len(args) == 4
        if retry:
            assert not self.active, 'Retry was admitted alongside another worker'
        assert not any(future.retry for future in self.active), 'Normal worker admitted during retry'
        future = FakeFuture(self, function, args)
        self.active.add(future)
        self.harness.fixture.events.append(('submit', args[0], 'retry' if retry else 'baseline'))
        return future


class SchedulerHarness:
    def __init__(self, fixture, completions):
        self.fixture, self.completions = fixture, list(completions)
        futures = types.SimpleNamespace(ThreadPoolExecutor=lambda max_workers: FakePool(self, max_workers),
                                        FIRST_COMPLETED='synthetic-first-completed', wait=self.wait)
        fixture.ns['concurrent'] = types.SimpleNamespace(futures=futures)

    def wait(self, running, **kwargs):
        assert self.completions, 'Unexpected scheduler wait'
        names = self.completions.pop(0)
        if isinstance(names, str):
            names = [names]
        completed = {future for future in running if future.module in names}
        assert len(completed) == len(names), ('Unexpected active future set', names, list(running.values()))
        return completed, set(running) - completed

    def run(self, strict=()):
        with contextlib.redirect_stdout(io.StringIO()) as capture:
            result = self.fixture.ns['run'](list(self.fixture.nodes), 2, set(strict))
        checkpoint_path = self.fixture.base / 'build/replay-status.json'
        checkpoint = json.loads(checkpoint_path.read_text()) if checkpoint_path.exists() else {}
        DETAILS.append({'synthetic_only': True, 'events': self.fixture.events, 'exit_code': result,
                        'memory_retries': checkpoint.get('memory_retries', {}), 'log': capture.getvalue()})
        return result, checkpoint


class RetryPolicyTests(unittest.TestCase):
    def test_successful_retry_both_validators_and_embedded_original_bytes(self):
        fixture = Fixture()
        self.addCleanup(fixture.close)
        fixture.available = 12048
        name, q = fixture.complete_retry()
        self.assertEqual(fixture.ns['receipt_memory_mib'](name, fixture.nodes[name], q), 10000)
        self.assertTrue(fixture.ns['local_receipt_current'](name, fixture.nodes[name], False))
        summary = fixture.offline_check(name, q)
        self.assertEqual(summary['failed_receipt_sha256'], q['memoryRetry']['failed_receipt_sha256'])
        for key in ('receipt', 'log'):
            entry = q['memoryRetry']['history'][key]
            raw = base64.b64decode(q['memoryRetry']['failed_' + key + '_b64'])
            self.assertEqual(pathlib.Path(entry['path']).read_bytes(), raw)
            self.assertEqual(hashlib.sha256(raw).hexdigest(), entry['sha256'])

    def test_old_baseline_receipt_stays_valid_without_environment_or_envelope(self):
        fixture = Fixture()
        self.addCleanup(fixture.close)
        name = next(iter(fixture.nodes))
        self.assertTrue(fixture.ns['build_one'](name, fixture.nodes[name], False)[0])
        q = fixture.read(name)
        del q['environment_sha256']
        (fixture.receipts / (name + '.json')).write_text(json.dumps(q))
        self.assertTrue(fixture.ns['local_receipt_current'](name, fixture.nodes[name], False))
        self.assertIsNone(fixture.offline_check(name, q))
        fixture.events.clear()
        result, _ = SchedulerHarness(fixture, []).run()
        self.assertEqual(result, 0)
        self.assertEqual(fixture.events, [])

    def test_six_gib_baseline_retry(self):
        fixture = Fixture(('JainFirst.DiscRotatingFredholm',))
        self.addCleanup(fixture.close)
        name, q = fixture.complete_retry()
        self.assertEqual(q['memoryRetry']['baseline_memory_mib'], 6144)
        self.assertEqual(fixture.offline_check(name, q)['retry_memory_mib'], 10000)

    def test_tampering_is_rejected_by_both_independent_policies(self):
        fixture = Fixture(replay=True)
        self.addCleanup(fixture.close)
        name, original = fixture.complete_retry()
        self.assertTrue(fixture.ns['local_receipt_current'](name, fixture.nodes[name], False))
        fixture.offline_check(name, original, forced=True)
        def direct(change):
            q = copy.deepcopy(original)
            change(q)
            return q
        cases = {
            'tampered first receipt bytes': direct(lambda q: q['memoryRetry'].__setitem__('failed_receipt_b64', base64.b64encode(b'{}').decode())),
            'tampered first log hash': direct(lambda q: q['memoryRetry'].__setitem__('failed_log_sha256', '0' * 64)),
            'non-memory diagnostic with recomputed hashes': fixture.mutate_first(original, lambda q: None, b'killed\n'),
            'memory log tail with an additional diagnostic': fixture.mutate_first(
                original, lambda q: None, b'synthetic other error\n' + CONSTANTS['MEMORY_FAILURE_LOG']),
            'successful first invocation': fixture.mutate_first(original, lambda q: q.__setitem__('exit_code', 0)),
            'boolean first exit status': fixture.mutate_first(original, lambda q: q.__setitem__('exit_code', True)),
            'nested retry': fixture.mutate_first(original, lambda q: q.__setitem__('memoryRetry', {})),
            'first strictness changed': fixture.mutate_first(original, lambda q: q.__setitem__('warningAsError', True)),
            'first producer changed': fixture.mutate_first(original, lambda q: q['ciExecution'].__setitem__('GITHUB_RUN_ID', '999')),
            'first package options changed': fixture.mutate_first(original, lambda q: q.__setitem__('packageOptions', ['-DautoImplicit=false'])),
            'environment changed': direct(lambda q: q.__setitem__('environment_sha256', 'b' * 64)),
            'first source drift': fixture.mutate_first(original, lambda q: q['source_and_imports_before'].__setitem__(str(fixture.nodes[name]['source']), 'f' * 64)),
            'changed recursive source certificate': fixture.mutate_first(original, lambda q: q['sourceReplay']['after'].__setitem__('sha256', 'e' * 64)),
            'missing recursive certificate': fixture.mutate_first(original, lambda q: q.pop('sourceReplay')),
            'nonzero admission workers': direct(lambda q: q['memoryRetry']['admission'].__setitem__('other_workers', 1)),
            'insufficient admission memory': direct(lambda q: q['memoryRetry']['admission'].__setitem__('available_memory_mib', 12047)),
            'admission after retry start': direct(lambda q: q['memoryRetry']['admission'].__setitem__('unix_time', q['ciExecution']['started_unix_time'] + 10)),
            'second retry number': direct(lambda q: q['memoryRetry'].__setitem__('retry_number', 2)),
            'unreviewed retry budget': direct(lambda q: q['memoryRetry'].__setitem__('retry_memory_mib', 12000)),
            'noninteger retry budget': direct(lambda q: q['memoryRetry'].__setitem__('retry_memory_mib', 10000.0)),
            'noninteger baseline budget': direct(lambda q: q['memoryRetry'].__setitem__('baseline_memory_mib', 4096.0)),
            'unreviewed command memory': direct(lambda q: q['command'].__setitem__(2, '-M10001')),
            'history path escape': direct(lambda q: q['memoryRetry']['history']['receipt'].__setitem__('path', '/tmp/foreign')),
        }
        for label, q in cases.items():
            with self.subTest(case=label):
                with self.assertRaises((ValueError, KeyError, TypeError)):
                    fixture.ns['receipt_memory_mib'](name, fixture.nodes[name], q)
                with self.assertRaises((ValueError, KeyError, TypeError)):
                    fixture.offline_check(name, q, forced=True)
        DETAILS.append({'synthetic_only': True, 'dual_policy_rejection_cases': list(cases)})

    def test_owned_or_existing_ten_gib_failure_never_retries(self):
        for name in (sorted(OWNED)[0], 'JainFirst.Floer.Cards.TorusAlgebraBaseChange'):
            with self.subTest(module=name):
                fixture = Fixture((name,))
                try:
                    baseline = fixture.ns['module_memory_mib'](name)
                    fixture.behavior[(name, baseline)] = 'memory'
                    fixture.ns['build_one'](name, fixture.nodes[name], name in OWNED)
                    with self.assertRaises(ValueError):
                        fixture.ns['memory_retry_request'](name, fixture.nodes[name], name in OWNED, 1)
                finally:
                    fixture.close()

    def test_forced_module_still_needs_current_run_after_valid_retry(self):
        fixture = Fixture(replay=True)
        self.addCleanup(fixture.close)
        name, q = fixture.complete_retry()
        q = fixture.mutate_first(q, lambda first: first['ciExecution'].__setitem__('GITHUB_RUN_ID', '999'))
        q['ciExecution']['GITHUB_RUN_ID'] = '999'
        q['memoryRetry']['retry_ci']['GITHUB_RUN_ID'] = '999'
        self.assertEqual(fixture.ns['receipt_memory_mib'](name, fixture.nodes[name], q), 10000)
        with self.assertRaisesRegex(ValueError, 'not fresh'):
            fixture.offline_check(name, q, forced=True)

    def test_forced_first_attempt_must_also_be_inside_run_window(self):
        fixture = Fixture(replay=True)
        self.addCleanup(fixture.close)
        name, q = fixture.complete_retry()
        def predate_run(first):
            first['ciExecution']['started_unix_time'] = q['ciExecution']['started_unix_time'] - 10
            first['sourceReplay']['started_unix_time'] = first['ciExecution']['started_unix_time']
        q = fixture.mutate_first(q, predate_run)
        self.assertEqual(fixture.ns['receipt_memory_mib'](name, fixture.nodes[name], q), 10000)
        with self.assertRaisesRegex(ValueError, 'predates the authenticated run'):
            fixture.offline_check(name, q, forced=True)

    def test_unchanged_strict_fresh_audit_and_cache_gates(self):
        baseline = json.loads((ROOT / 'BASELINE.json').read_text())['files']
        for name in ('run_validation.py', 'expected-sources.json', 'transitive-source-replay-policy.json',
                     'package_candidate_evidence.py', 'ci_common.py'):
            relative = '.github/scripts/base-conservation/' + name
            self.assertEqual(hashlib.sha256((ROOT / relative).read_bytes()).hexdigest(), baseline[relative])


class RetrySchedulerTests(unittest.TestCase):
    NAMES = ('JainFirst.SyntheticA', 'JainFirst.SyntheticB', 'JainFirst.SyntheticC')

    def fixture(self):
        fixture = Fixture(self.NAMES)
        self.addCleanup(fixture.close)
        fixture.behavior[(self.NAMES[0], 4096)] = 'memory'
        return fixture

    def test_retry_drains_worker_and_blocks_new_normal_admissions(self):
        fixture = self.fixture()
        a, b, c = self.NAMES
        result, checkpoint = SchedulerHarness(fixture, [a, b, a, c]).run()
        self.assertEqual(result, 0)
        self.assertEqual([event for event in fixture.events if event[0] == 'submit'],
                         [('submit', a, 'baseline'), ('submit', b, 'baseline'),
                          ('submit', a, 'retry'), ('submit', c, 'baseline')])
        self.assertEqual(checkpoint['memory_retries'][a]['status'], 'succeeded')

    def test_simultaneous_failures_retry_serially(self):
        fixture = self.fixture()
        a, b, c = self.NAMES
        fixture.behavior[(b, 4096)] = 'memory'
        result, checkpoint = SchedulerHarness(fixture, [[a, b], a, b, c]).run()
        self.assertEqual(result, 0)
        self.assertEqual([event for event in fixture.events if event[0] == 'submit'],
                         [('submit', a, 'baseline'), ('submit', b, 'baseline'),
                          ('submit', a, 'retry'), ('submit', b, 'retry'), ('submit', c, 'baseline')])
        self.assertEqual(set(checkpoint['memory_retry_attempted']), {a, b})

    def test_non_memory_failure_during_drain_cancels_retry(self):
        fixture = self.fixture()
        a, b, _ = self.NAMES
        fixture.behavior[(b, 4096)] = 'other'
        result, checkpoint = SchedulerHarness(fixture, [a, b]).run()
        self.assertEqual(result, 1)
        self.assertFalse(any(event[-1] == 'retry' for event in fixture.events if event[0] == 'submit'))
        self.assertEqual(checkpoint['memory_retries'][a]['status'], 'cancelled-after-fatal-failure')

    def test_input_drift_during_drain_is_fatal(self):
        fixture = self.fixture()
        a, b, _ = self.NAMES
        fixture.after_compile = lambda name, budget: fixture.nodes[a]['source'].write_text('drift') if name == b else None
        result, checkpoint = SchedulerHarness(fixture, [a, b]).run()
        self.assertEqual(result, 1)
        self.assertEqual(checkpoint['memory_retries'][a]['status'], 'admission-failed')
        self.assertFalse(checkpoint['memory_retry_attempted'])

    def test_insufficient_resource_admission_is_fatal(self):
        fixture = self.fixture()
        a, b, _ = self.NAMES
        def lower_memory(name, budget):
            if name == b:
                fixture.available = 12047
        fixture.after_compile = lower_memory
        result, checkpoint = SchedulerHarness(fixture, [a, b]).run()
        self.assertEqual(result, 1)
        self.assertIn('12048', checkpoint['memory_retries'][a]['error'])

    def test_second_memory_failure_is_fatal_with_embedded_first_failure(self):
        fixture = self.fixture()
        a, b, _ = self.NAMES
        fixture.behavior[(a, 10000)] = 'memory'
        result, checkpoint = SchedulerHarness(fixture, [a, b, a]).run()
        self.assertEqual(result, 1)
        self.assertEqual(checkpoint['memory_retries'][a]['status'], 'failed')
        q = fixture.read(a)
        self.assertEqual(q['memoryRetry']['retry_number'], 1)
        self.assertEqual(len([event for event in fixture.events if event[:2] == ('compile', a)]), 2)
        self.assertFalse(fixture.ns['local_receipt_current'](a, fixture.nodes[a], False))

    def test_diagnostics_select_original_history_on_success_and_incomplete_run(self):
        package_tree = ast.parse((SCRIPTS / 'package_evidence.py').read_text())
        function = next(node for node in package_tree.body if isinstance(node, ast.FunctionDef)
                        and node.name == 'retry_diagnostic_evidence')
        for final_behavior in ('success', 'memory'):
            with self.subTest(retry_result=final_behavior):
                fixture = self.fixture()
                a, b, c = self.NAMES
                fixture.behavior[(a, 10000)] = final_behavior
                events = [a, b, a, c] if final_behavior == 'success' else [a, b, a]
                _, checkpoint = SchedulerHarness(fixture, events).run()
                namespace = {'re': re, 'Path': pathlib.Path, 'BUILD': fixture.base / 'build',
                             'require': fixture.ns['retry_require']}
                exec(compile(ast.Module(body=[function], type_ignores=[]), 'diagnostic-function-only', 'exec'), namespace)
                modules, histories = namespace['retry_diagnostic_evidence'](checkpoint)
                self.assertEqual(modules, {a})
                self.assertEqual(len(histories), 2)
                for path, relative, expected in histories:
                    self.assertTrue(relative.startswith('retry-history/'))
                    self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(), expected)
                corrupt = copy.deepcopy(checkpoint)
                corrupt['memory_retries'][a]['history']['receipt']['path'] = '/tmp/foreign'
                with self.assertRaises(ValueError):
                    namespace['retry_diagnostic_evidence'](corrupt)


if __name__ == '__main__':
    suite = unittest.defaultTestLoader.loadTestsFromModule(__import__(__name__))
    stream = io.StringIO()
    started = time.monotonic()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    report = {'kind': 'synthetic-memory-retry-tests-not-proof-evidence', 'success': result.wasSuccessful(),
              'tests': result.testsRun, 'failures': len(result.failures), 'errors': len(result.errors),
              'seconds': round(time.monotonic() - started, 3), 'test_log': stream.getvalue(),
              'no_real_compiler_invocation': True, 'no_active_ci_files_modified': True}
    (ROOT / 'test-results.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    (ROOT / 'test-details.json').write_text(json.dumps(DETAILS, indent=2, sort_keys=True) + '\n')
    print(json.dumps(report, indent=2, sort_keys=True))
    raise SystemExit(0 if result.wasSuccessful() else 1)
