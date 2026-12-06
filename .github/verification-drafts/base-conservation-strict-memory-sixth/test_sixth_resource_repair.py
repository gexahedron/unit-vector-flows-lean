#!/usr/bin/env python3
"""Synthetic resource-policy checks; no CI builder import or real compiler."""
import ast
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import types
import unittest
import zipfile

import yaml

sys.dont_write_bytecode = True
ROOT = Path(__file__).parent
CI = ROOT.parent / 'ci-worktree'
BASE_COMMIT = '49d72d46b34dda176691b6569e4bd24773d4335f'
SCRIPTS = ROOT / '.github/scripts/base-conservation'
PREFIX = '.github/scripts/base-conservation/'
FIFTH_KEY = 'base-conservation-v1-linux-x64-1cabafaff1e8a0c9833e419511dd08a774218a27-db7f559d05795e7a-run-47634734963-attempt-1'
DIAGNOSTICS = ROOT.parent / 'ci-run-47634734963/diagnostics.zip'
DAG_SHA = 'e9ac5bb44689935cf4003877ed00ab420ff7f910f30d0d664395ba8b71161d9d'


def load_module(name, path):
    specification = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(module)
    return module


def baseline(relative):
    return subprocess.check_output(['git', 'show', BASE_COMMIT + ':' + relative], cwd=CI)


regression = load_module('sixth_synthetic_regression', ROOT / 'test_memory_retry.py')
verifier = load_module('sixth_read_only_verifier', SCRIPTS / 'verify_candidate_evidence.py')
SPEC = json.loads((SCRIPTS / 'expected-sources.json').read_bytes())
OWNED = set(SPEC['targets'])
OLD_BUILDER = ast.parse(baseline(PREFIX + 'lean_build.py'))
OLD_VERIFIER_SOURCE = baseline(PREFIX + 'verify_candidate_evidence.py')
OLD_VERIFIER = ast.parse(OLD_VERIFIER_SOURCE)
old_verifier = {'__name__': 'read_only_baseline_verifier'}
exec(compile(OLD_VERIFIER_SOURCE, 'baseline-offline-verifier-only', 'exec'), old_verifier)
require_dag = DIAGNOSTICS.read_bytes()
assert hashlib.sha256(require_dag).hexdigest() == 'edbcc51bcb9c40100752b4c53e2ff60ea7154cfab40090d201475face2e358a8'
with zipfile.ZipFile(io.BytesIO(require_dag)) as source:
    assert source.namelist().count('run/full-source-dag-before.json') == 1
    raw_dag = source.read('run/full-source-dag-before.json')
assert hashlib.sha256(raw_dag).hexdigest() == DAG_SHA
DAG = json.loads(raw_dag)


class OwnedIsolationPool(regression.FakePool):
    def submit(self, function, *args):
        if args[0] in OWNED:
            assert not self.active, 'Owned initial invocation overlaps another worker'
        assert not any(future.module in OWNED for future in self.active), 'Worker admitted during owned invocation'
        return super().submit(function, *args)


def run_owned_scheduler(fixture, completions, strict):
    harness = regression.SchedulerHarness(fixture, completions)
    fixture.ns['concurrent'].futures.ThreadPoolExecutor = lambda max_workers: OwnedIsolationPool(harness, max_workers)
    return harness.run(strict)


class SixthResourceTests(unittest.TestCase):
    def test_exact_eleven_budget_changes_and_live_offline_agreement_on_full_dag(self):
        fixture = regression.Fixture()
        self.addCleanup(fixture.close)
        old_budget = next(node for node in OLD_BUILDER.body if isinstance(node, ast.FunctionDef)
                          and node.name == 'module_memory_mib')
        namespace = {}
        exec(compile(ast.Module(body=[old_budget], type_ignores=[]), 'baseline-budget-only', 'exec'), namespace)
        changed = set()
        self.assertEqual(len(DAG['modules']), 11608)
        self.assertEqual(len(OWNED), 11)
        for name, node in DAG['modules'].items():
            current = fixture.ns['module_memory_mib'](name)
            previous = namespace['module_memory_mib'](name)
            if current != previous:
                changed.add(name)
                self.assertEqual((previous, current), (4096, 10000))
            self.assertEqual(verifier.checked_receipt_budget(name, {}, node, name in OWNED)[0], current)
        self.assertEqual(changed, OWNED)
        old_isolation = next(ast.literal_eval(node.value) for node in OLD_BUILDER.body
                             if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name)
                             and node.targets[0].id == 'ISOLATED_MODULES')
        new_isolation = regression.CONSTANTS['ISOLATED_MODULES']
        self.assertEqual(new_isolation - old_isolation, OWNED)
        self.assertEqual(old_isolation - new_isolation, set())
        for lookalike in ('JainFirst.Pairwise.NativeBaseStageLimitingOther',
                          'JainFirst.Pairwise.NativeBaseStageLimitingAuditExtra'):
            self.assertEqual(fixture.ns['module_memory_mib'](lookalike), 4096)
            self.assertNotIn(lookalike, new_isolation)

    def test_each_strict_receipt_retains_exact_command_and_rejects_old_budget_or_lost_strictness(self):
        for name in sorted(OWNED):
            with self.subTest(module=name):
                fixture = regression.Fixture((name,))
                try:
                    self.assertTrue(fixture.ns['build_one'](name, fixture.nodes[name], True)[0])
                    q = fixture.read(name)
                    self.assertEqual(q['command'][1:4], ['-j1', '-M10000', '-DwarningAsError=true'])
                    self.assertTrue(q['warningAsError'])
                    self.assertNotIn('memoryRetry', q)
                    self.assertTrue(fixture.ns['local_receipt_current'](name, fixture.nodes[name], True))
                    self.assertIsNone(fixture.offline_check(name, q, forced=True, strict=True))
                    for kind in ('old-budget', 'lost-strictness'):
                        bad = copy.deepcopy(q)
                        if kind == 'old-budget':
                            bad['command'][2] = '-M4096'
                        else:
                            bad['command'].remove('-DwarningAsError=true')
                            bad['warningAsError'] = False
                        (fixture.receipts / (name + '.json')).write_text(json.dumps(bad))
                        self.assertFalse(fixture.ns['local_receipt_current'](name, fixture.nodes[name], True))
                        with self.assertRaises(ValueError):
                            fixture.offline_check(name, bad, forced=True, strict=True)
                finally:
                    fixture.close()

    def test_all_other_builder_and_verifier_function_bodies_are_unchanged(self):
        for old_tree, new_tree, exception in (
            (OLD_BUILDER, ast.parse((SCRIPTS / 'lean_build.py').read_bytes()), 'module_memory_mib'),
            (OLD_VERIFIER, ast.parse((SCRIPTS / 'verify_candidate_evidence.py').read_bytes()), 'checked_receipt_budget')):
            old = {node.name: node for node in old_tree.body if isinstance(node, ast.FunctionDef)}
            new = {node.name: node for node in new_tree.body if isinstance(node, ast.FunctionDef)}
            self.assertEqual(set(old), set(new))
            for name in old.keys() - {exception}:
                self.assertEqual(ast.dump(old[name]), ast.dump(new[name]), name)
            restored = copy.deepcopy(new[exception])
            if exception == 'module_memory_mib':
                restored.body = restored.body[1:]
            else:
                assignment = next(node for node in restored.body if isinstance(node, ast.Assign)
                                  and node.targets[0].id == 'baseline')
                assignment.value = ast.Call(func=ast.Name(id='memory_mib', ctx=ast.Load()),
                                            args=[ast.Name(id='name', ctx=ast.Load())], keywords=[])
            self.assertEqual(ast.dump(old[exception]), ast.dump(restored))

    def test_frozen_sources_forced_twenty_one_and_fourteen_recursive_certificates_unchanged(self):
        for name in ('expected-sources.json', 'transitive-source-replay-policy.json', 'export-request.json',
                     'run_validation.py', 'ci_common.py', 'package_candidate_evidence.py', 'package_evidence.py'):
            self.assertEqual((SCRIPTS / name).read_bytes(), baseline(PREFIX + name), name)
        affected = set(json.loads((SCRIPTS / 'export-request.json').read_bytes())['excluded_forced_local_modules'])
        self.assertEqual((len(affected), len(OWNED | affected)), (14, 21))
        order = verifier.topological(DAG['modules'])
        old = old_verifier['replay_certificates'](DAG, order, affected)
        new = verifier.replay_certificates(DAG, order, affected)
        self.assertEqual(len(new), 14)
        self.assertEqual(old, new)

    def test_owned_initial_invocation_drains_existing_workers_and_runs_alone(self):
        name = 'JainFirst.Pairwise.NativeBaseStageLimitingFredholm'
        names = ('JainFirst.AInitialWorker', 'JainFirst.BInitialWorker', name, 'JainFirst.ZLaterWorker')
        fixture = regression.Fixture(names)
        self.addCleanup(fixture.close)
        status, checkpoint = run_owned_scheduler(fixture, list(names), {name})
        self.assertEqual(status, 0)
        self.assertEqual([event for event in fixture.events if event[0] == 'submit'],
                         [('submit', item, 'baseline') for item in names])
        self.assertEqual(checkpoint['memory_retries'], {})
        self.assertIn(('compile', name, 10000), fixture.events)
        self.assertTrue(fixture.read(name)['warningAsError'])

    def test_owned_initial_admission_requires_twelve_thousand_forty_eight_mib(self):
        name = 'JainFirst.Pairwise.NativeBaseStageLimitingFredholm'
        for available, expected in ((12047, 1), (12048, 0)):
            with self.subTest(available=available):
                fixture = regression.Fixture((name,))
                try:
                    fixture.available = available
                    status, checkpoint = run_owned_scheduler(fixture, [] if expected else [name], {name})
                    self.assertEqual(status, expected)
                    self.assertEqual(checkpoint['memory_retries'], {})
                    self.assertEqual(len([event for event in fixture.events if event[0] == 'compile']), 1 - expected)
                finally:
                    fixture.close()

    def test_owned_memory_failure_is_fatal_without_automatic_retry(self):
        name = 'JainFirst.Pairwise.NativeBaseStageLimitingFredholm'
        fixture = regression.Fixture((name,))
        self.addCleanup(fixture.close)
        fixture.behavior[(name, 10000)] = 'memory'
        status, checkpoint = run_owned_scheduler(fixture, [name], {name})
        self.assertEqual(status, 1)
        self.assertEqual(checkpoint['memory_retry_attempted'], [])
        self.assertEqual(checkpoint['memory_retries'], {})
        self.assertEqual([event for event in fixture.events if event[0] == 'compile'], [('compile', name, 10000)])
        self.assertNotIn('memoryRetry', fixture.read(name))

    def test_workflow_requires_only_exact_fifth_checkpoint_before_compiler(self):
        relative = '.github/workflows/base-conservation-validation.yml'
        workflow = yaml.safe_load((ROOT / relative).read_bytes())
        previous = yaml.safe_load(baseline(relative))
        steps, old_steps = workflow['jobs']['conservation']['steps'], previous['jobs']['conservation']['steps']
        restore = next(step for step in steps if step.get('id') == 'project-cache')
        old_restore = next(step for step in old_steps if step.get('id') == 'project-cache')
        self.assertEqual(restore['with']['restore-keys'].splitlines(), [FIFTH_KEY])
        without_keys = lambda row: {key: value for key, value in row['with'].items() if key != 'restore-keys'}
        self.assertEqual(without_keys(restore), without_keys(old_restore))
        guard = next(step for step in steps if step['name'] == 'Require the explicit fifth-run checkpoint')
        self.assertEqual(guard['env'], {'CONSERVATION_RESTORED_CACHE_KEY': '${{ steps.project-cache.outputs.cache-matched-key }}'})
        command = 'test "$CONSERVATION_RESTORED_CACHE_KEY" = ' + repr(FIFTH_KEY) + '\n'
        self.assertEqual(guard['run'], command)
        compiler = next(step for step in steps if step.get('id') == 'validation')
        self.assertEqual(steps.index(guard), steps.index(restore) + 1)
        self.assertEqual(steps.index(compiler), steps.index(guard) + 1)
        self.assertEqual([step for step in steps if step not in (guard, restore)],
                         [step for step in old_steps if step != old_restore])
        for key in (FIFTH_KEY, '', FIFTH_KEY.rsplit('-run-', 1)[0], FIFTH_KEY.rsplit('47634734963', 1)[0],
                    FIFTH_KEY.replace('47634734963', '47630809739'), FIFTH_KEY + '-unexpected', '$(false)'):
            result = subprocess.run(['/bin/bash', '-e', '-o', 'pipefail', '-c', command],
                                    env={**os.environ, 'CONSERVATION_RESTORED_CACHE_KEY': key},
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            self.assertEqual(result.returncode == 0, key == FIFTH_KEY)


if __name__ == '__main__':
    suite = unittest.TestSuite([unittest.defaultTestLoader.loadTestsFromModule(regression),
                               unittest.defaultTestLoader.loadTestsFromTestCase(SixthResourceTests)])
    stream = io.StringIO()
    result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    report = {'kind': 'synthetic-sixth-resource-repair-validation-not-proof-evidence', 'success': result.wasSuccessful(),
              'tests': result.testsRun, 'failures': len(result.failures), 'errors': len(result.errors),
              'previous_retry_tests': 15, 'resource_repair_tests': 8, 'dual_policy_tamper_cases': 23,
              'full_dag_modules': 11608, 'dag_sha256': DAG_SHA, 'changed_budgets': sorted(OWNED),
              'unchanged_other_module_budgets': 11597, 'owned_initial_memory_mib': 10000,
              'source_replay_certificates_unchanged': 14, 'forced_fresh_union_unchanged': 21,
              'real_compiler_invocations': 0, 'test_log': stream.getvalue()}
    (ROOT / 'test-results.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    (ROOT / 'test-details.json').write_text(json.dumps(regression.DETAILS, indent=2, sort_keys=True) + '\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'test_log'}, indent=2, sort_keys=True))
    if not result.wasSuccessful():
        print(stream.getvalue())
    raise SystemExit(0 if result.wasSuccessful() else 1)
