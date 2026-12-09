"""Portable trust-boundary tests for the pinned cache-only probe.

These use synthetic small API/marker/ZIP metadata and a fake compiler sentinel.
No network, Lean executable, artifact download, cache hydration or proof acceptance.
"""
from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import shutil
import tarfile
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile

HELPER = Path(__file__).resolve().parents[1] / 'given_boundary_cache_probe_20261209.py'
SPEC = importlib.util.spec_from_file_location('given_boundary_probe_under_test', HELPER)
probe = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = probe
SPEC.loader.exec_module(probe)


class CacheProbeTrustTests(unittest.TestCase):
    def setUp(self):
        repository = {'full_name': probe.REPOSITORY, 'id': probe.REPOSITORY_ID}
        self.controller = ('env:\n  JAIN_PROOF_SHA: ' + probe.PROOF + '\n'
                           'jobs:\n  scoped-verification:\n    steps:\n'
                           '      - uses: actions/checkout@v4\n        with:\n'
                           '          ref: ${{ env.JAIN_PROOF_SHA }}\n').encode()
        self.run = {
            'id': probe.RUN, 'run_attempt': probe.ATTEMPT,
            'head_sha': probe.CONTROLLER, 'head_branch': 'codex/native-limit-verify-20261209-ba51',
            'path': '.github/workflows/native-limit-diagnostic-ba51.yml',
            'event': 'push', 'status': 'completed', 'conclusion': 'success',
            'repository': repository, 'head_repository': repository,
        }
        self.artifact = {
            'id': probe.ARTIFACT, 'name': 'lean-checkpoint-1', 'expired': False,
            'size_in_bytes': 3771479174, 'digest': 'sha256:' + probe.ZIP_SHA,
            'workflow_run': {'id': probe.RUN, 'head_sha': probe.CONTROLLER,
                             'head_branch': 'codex/native-limit-verify-20261209-ba51',
                             'repository_id': probe.REPOSITORY_ID,
                             'head_repository_id': probe.REPOSITORY_ID},
        }
        step_names = [
            'Set up job', 'Check out the exact proof commit', 'Run actions/setup-python@v5',
            'Bind all source inputs and the explicit contribution scope',
            'Install the pinned Lean toolchain', 'Compute compatible cache key',
            'Plan every explicit implementation and exhaustive audit root',
            'Restore compatible incremental artifacts',
            'Restore the pinned successful main checkpoint on a cache miss',
            'Restore locked package sources and official mathlib cache',
            'Build exact dependencies and freshly elaborate the entire contribution',
            'Verify unchanged proof inputs', 'Preserve compatible dependency progress',
            'Upload source-bound diagnostics and fresh outputs',
            'Package compatible dependency progress', 'Upload portable dependency checkpoint',
            'Post Run actions/setup-python@v5', 'Post Check out the exact proof commit',
            'Complete job',
        ]
        self.job = {'id': probe.JOB, 'run_id': probe.RUN, 'run_attempt': probe.ATTEMPT,
                    'head_sha': probe.CONTROLLER,
                    'head_branch': 'codex/native-limit-verify-20261209-ba51',
                    'status': 'completed', 'conclusion': 'success', 'name': 'scoped-verification',
                    'steps': [{'name': name, 'number': index + 1, 'status': 'completed',
                               'conclusion': 'skipped' if index == 8 else 'success'}
                              for index, name in enumerate(step_names)]}
        self.identity = {
            'schema': 'jain-lean-checkpoint-v1', 'platform': 'Linux', 'architecture': 'x86_64',
            'compiler_sha256': 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
            'compiler_version': 'Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)',
            'lake_version': 'Lake version 5.0.0-src+611c117 (Lean version 4.36.0)',
            'configuration': dict(probe.CONFIG_SHA),
        }
        self.marker = {
            'schema': 'jain-lean-checkpoint-v1', 'identity': copy.deepcopy(self.identity),
            'source_commit': probe.PROOF, 'acceptance': 'cache-and-progress-only',
            'producer': {'GITHUB_REPOSITORY': probe.REPOSITORY,
                         'GITHUB_EVENT_NAME': 'push', 'GITHUB_RUN_ID': str(probe.RUN),
                         'GITHUB_RUN_ATTEMPT': str(probe.ATTEMPT),
                         'GITHUB_SHA': probe.CONTROLLER, 'GITHUB_WORKFLOW_SHA': probe.CONTROLLER},
            'files_sha256': {'cache/46bc52e7df9951794fac271d46a5013a/artifacts/0000000000000001.olean': 'a' * 64},
        }
        self.specification = {'action': 'pair-square--boundary-weight-identity',
                              'roots': list(probe.TARGETS), 'audits': [probe.AUDIT]}

    def provider(self, run=None, artifact=None, job=None, controller=None):
        with patch.object(probe, 'CONTROLLER_WORKFLOW_SHA', hashlib.sha256(self.controller).hexdigest()):
            return probe.validate_provider(
                self.run if run is None else run,
                self.artifact if artifact is None else artifact,
                self.job if job is None else job,
                self.controller if controller is None else controller)

    def marker_check(self, marker=None, current_identity=None, raw=None):
        value = self.marker if marker is None else marker
        data = json.dumps(value, sort_keys=True).encode() if raw is None else raw
        # Production constants remain immutable outside this private import.
        # Tiny fixture pins avoid a 105580-entry test artifact dependency.
        with patch.object(probe, 'MARKER_SHA', hashlib.sha256(data).hexdigest()), \
             patch.object(probe, 'FILE_COUNT', 1):
            return probe.validate_marker(data, self.identity if current_identity is None else current_identity)

    def test_named_pins_and_targets_match_the_reviewed_contract(self):
        expected = {
            'REPOSITORY': 'gexahedron/unit-vector-flows-lean', 'REPOSITORY_ID': 1477884363,
            'RUN': 48268937741, 'ATTEMPT': 1, 'JOB': 148181437046, 'ARTIFACT': 16266754563,
            'CONTROLLER': '2a78f33cd8390049050510e39cf2f87b0e08fb75',
            'PROOF': '48d2cf79ff4e0394e1ade73797eb36e80d83b733',
            'ZIP_SHA': 'cd8587a50dd9183c448cd4f14b50ef5358f39c1df72b5397c9633b9d8fe2d2d4',
            'INNER_SHA': 'faa0adc2d09e4070e7f49627bc2490284ea4b9f978ebf38342e06fc11a53e783',
            'MARKER_SHA': 'a6af154514dcc3495d30b648239129444e23933a47598e602179313fd0cfb666',
            'CONTROLLER_WORKFLOW_SHA': 'd9498af6d5e374d7147c859f2a37c54d57682b76ca2390edde19195dd01240cf',
            'FILE_COUNT': 105580,
        }
        for name, value in expected.items():
            with self.subTest(pin=name):
                self.assertEqual(getattr(probe, name), value)
        self.assertEqual(probe.CONFIG_SHA, {
            'lean-toolchain': '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a',
            'lakefile.toml': '112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d',
            'lake-manifest.json': '540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10',
        })
        prefix = 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.'
        self.assertEqual(list(probe.TARGETS), [prefix + name for name in (
            'PositiveFaceWeightedContribution', 'PositiveFaceWeightReadback',
            'PositiveBoundaryWeightCore', 'PositiveBoundaryWeightTrine', 'PositiveBoundaryWeightStage')])
        self.assertEqual(probe.AUDIT, prefix + 'GivenBoundaryWeightAudit20261209')

    def test_pinned_provider_keeps_controller_and_proof_distinct(self):
        self.assertNotEqual(probe.CONTROLLER, probe.PROOF)
        self.provider()
        self.marker_check()
        self.assertEqual(self.run['head_sha'], probe.CONTROLLER)
        self.assertEqual(self.marker['source_commit'], probe.PROOF)

    def test_each_run_identity_and_status_boundary_is_checked(self):
        mutations = [
            ('id', probe.RUN + 1), ('run_attempt', 2), ('head_sha', probe.PROOF),
            ('path', '.github/workflows/unreviewed.yml'), ('event', 'pull_request'),
            ('status', 'in_progress'), ('conclusion', 'failure'),
            ('repository', {'full_name': 'elsewhere/repo', 'id': probe.REPOSITORY_ID}),
            ('head_repository', {'full_name': probe.REPOSITORY, 'id': 1}),
        ]
        for field, value in mutations:
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.provider(run=self.run | {field: value})

    def test_each_artifact_identity_and_origin_boundary_is_checked(self):
        mutations = [
            ('id', probe.ARTIFACT + 1), ('name', 'lean-checkpoint-2'), ('expired', True),
            ('size_in_bytes', self.artifact['size_in_bytes'] + 1),
            ('digest', 'sha256:' + '0' * 64),
            ('workflow_run', self.artifact['workflow_run'] | {'id': probe.RUN + 1}),
            ('workflow_run', self.artifact['workflow_run'] | {'head_sha': probe.PROOF}),
            ('workflow_run', self.artifact['workflow_run'] | {'repository_id': 1}),
            ('workflow_run', self.artifact['workflow_run'] | {'head_repository_id': 1}),
        ]
        for field, value in mutations:
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                self.provider(artifact=self.artifact | {field: value})

    def test_job_identity_and_successful_runtime_lineage_are_required(self):
        for field, value in [('id', probe.JOB + 1), ('run_id', probe.RUN + 1),
                             ('run_attempt', 2), ('head_sha', probe.PROOF),
                             ('status', 'in_progress'), ('conclusion', 'failure')]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.provider(job=self.job | {field: value})
        job = copy.deepcopy(self.job)
        step = next(s for s in job['steps'] if s['name'] == 'Build exact dependencies and freshly elaborate the entire contribution')
        step['conclusion'] = 'failure'
        with self.assertRaises(ValueError):
            self.provider(job=job)

    def test_named_job_steps_are_unique_present_and_completed(self):
        build_name = 'Build exact dependencies and freshly elaborate the entire contribution'
        missing = copy.deepcopy(self.job)
        missing['steps'] = [step for step in missing['steps'] if step['name'] != build_name]
        duplicated = copy.deepcopy(self.job)
        duplicated['steps'].append(copy.deepcopy(next(step for step in duplicated['steps'] if step['name'] == build_name)))
        incomplete = copy.deepcopy(self.job)
        next(step for step in incomplete['steps'] if step['name'] == build_name)['status'] = 'in_progress'
        for name, job in [('missing', missing), ('duplicate', duplicated), ('incomplete', incomplete)]:
            with self.subTest(case=name), self.assertRaises(ValueError):
                self.provider(job=job)

    def test_changed_controller_bytes_are_not_accepted(self):
        with self.assertRaises(ValueError):
            self.provider(controller=self.controller + b'\n# changed controller\n')

    def test_marker_source_and_each_producer_field_are_bound(self):
        for field, value in [('source_commit', probe.CONTROLLER),
                             ('schema', 'unreviewed-schema'), ('acceptance', 'accepted-proof')]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.marker_check(marker=self.marker | {field: value})
        for field, value in [('GITHUB_REPOSITORY', 'elsewhere/repo'), ('GITHUB_EVENT_NAME', 'pull_request'),
                             ('GITHUB_RUN_ID', str(probe.RUN + 1)), ('GITHUB_RUN_ATTEMPT', '2'),
                             ('GITHUB_SHA', probe.PROOF), ('GITHUB_WORKFLOW_SHA', probe.PROOF)]:
            marker = copy.deepcopy(self.marker)
            marker['producer'][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.marker_check(marker=marker)

    def test_marker_digest_and_inventory_count_remain_mandatory(self):
        raw = json.dumps(self.marker, sort_keys=True).encode()
        with patch.object(probe, 'MARKER_SHA', hashlib.sha256(raw).hexdigest()), \
             patch.object(probe, 'FILE_COUNT', 1), self.assertRaises(ValueError):
            probe.validate_marker(raw + b' ', self.identity)
        marker = copy.deepcopy(self.marker)
        marker['files_sha256']['cache/second'] = 'b' * 64
        with self.assertRaises(ValueError):
            self.marker_check(marker=marker)

    def test_each_current_configuration_and_compiler_mismatch_is_rejected(self):
        for name in probe.CONFIG_SHA:
            identity = copy.deepcopy(self.identity)
            identity['configuration'][name] = '0' * 64
            with self.subTest(configuration=name), self.assertRaises(ValueError):
                self.marker_check(current_identity=identity)
        for field, value in [('compiler_sha256', '0' * 64), ('platform', 'Darwin'), ('architecture', 'arm64')]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.marker_check(current_identity=self.identity | {field: value})

    def test_exact_five_targets_exclude_the_audit(self):
        self.assertEqual(len(probe.TARGETS), 5)
        self.assertNotIn(probe.AUDIT, probe.TARGETS)
        result = probe.validate_spec(self.specification)
        self.assertEqual(result, list(probe.TARGETS))
        self.assertNotIn(probe.AUDIT, result)
        cases = [
            self.specification | {'action': 'different-action'},
            self.specification | {'roots': list(probe.TARGETS) + [probe.AUDIT]},
            self.specification | {'roots': list(probe.TARGETS[:-1])},
            self.specification | {'roots': list(probe.TARGETS[:-1]) + [probe.TARGETS[0]]},
            self.specification | {'roots': list(probe.TARGETS[:-1]) + ['JainFirst.Injected; touch /tmp/probe-injected']},
            self.specification | {'roots': list(probe.TARGETS[:-1]) + ['$(touch /tmp/probe-injected)']},
            self.specification | {'audits': []},
            self.specification | {'audits': [probe.AUDIT, 'JainFirst.ExtraAudit']},
        ]
        for specification in cases:
            with self.subTest(specification=specification), self.assertRaises(ValueError):
                probe.validate_spec(specification)

    def test_cache_only_result_classification_does_not_claim_build_or_acceptance(self):
        self.assertEqual(probe.classification(0), 'cache-only-completed')
        self.assertEqual(probe.classification(3), 'build-required')
        for code in [1, 2, 4, 97, 124, -15]:
            with self.subTest(code=code):
                self.assertEqual(probe.classification(code), 'probe-failed')
        for code in [0, 3, 1, 97]:
            with self.subTest(code=code, blocked=True):
                self.assertEqual(probe.classification(code, blocked=1), 'unexpected-compiler-invocation')

    def test_disk_shortage_fails_without_writing(self):
        with tempfile.TemporaryDirectory(prefix='probe-disk-fixture-') as name:
            root = Path(name)
            before = list(root.iterdir())
            with patch.object(probe.shutil, 'disk_usage', return_value=SimpleNamespace(free=100)):
                with self.assertRaises(ValueError):
                    probe.require_space(root, 101)
                self.assertEqual(list(root.iterdir()), before)
                probe.require_space(root, 100)
                self.assertEqual(list(root.iterdir()), before)

    @staticmethod
    def zip_info(name, size, mode=stat.S_IFREG | 0o644):
        info = zipfile.ZipInfo(name)
        info.create_system = 3
        info.external_attr = mode << 16
        info.file_size = size
        return info

    def good_zip(self):
        return [self.zip_info('checkpoint.tar.gz', 3771478816),
                self.zip_info('checkpoint.sha256', 84)]

    def test_zip_contains_only_two_exact_regular_entries(self):
        probe.validate_zip(self.good_zip())
        invalid = [
            [self.zip_info('checkpoint.tar.gz', 3771478816), self.zip_info('checkpoint.tar.gz', 3771478816)],
            self.good_zip() + [self.zip_info('extra', 1)],
            [self.zip_info('checkpoint.tar.gz', 3771478816, stat.S_IFLNK | 0o777), self.good_zip()[1]],
            [self.zip_info('checkpoint.tar.gz', 3771478815), self.good_zip()[1]],
            [self.good_zip()[0], self.zip_info('checkpoint.sha256', 85)],
        ]
        for name in ['../checkpoint.tar.gz', '/checkpoint.tar.gz', 'nested/checkpoint.tar.gz',
                     '..\\checkpoint.tar.gz', 'checkpoint.tar.gz/']:
            invalid.append([self.zip_info(name, 3771478816), self.good_zip()[1]])
        for infos in invalid:
            with self.subTest(names=[x.filename for x in infos]), self.assertRaises(ValueError):
                probe.validate_zip(infos)


class CompilerGuardSentinelTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='probe-fake-compiler-')
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.trace = self.root / 'fake-executed.jsonl'
        self.guard_log = self.root / 'guard.jsonl'
        self.fake = self.root / 'fake-compiler'
        self.fake.write_text('#!' + sys.executable + '\n' +
            'import json, os, pathlib, sys\n'
            'with pathlib.Path(os.environ["FAKE_COMPILER_TRACE"]).open("a") as f:\n'
            '    f.write(json.dumps(sys.argv[1:]) + "\\n")\n'
            'print("FAKE QUERY ONLY")\n')
        self.fake.chmod(0o755)

    def invoke(self, args):
        env = os.environ.copy()
        env.update(JAIN_PROBE_REAL_LEAN=str(self.fake), JAIN_PROBE_GUARD_LOG=str(self.guard_log),
                   FAKE_COMPILER_TRACE=str(self.trace), PYTHONDONTWRITEBYTECODE='1')
        wrapper = ('import runpy, sys; '
                   'namespace = runpy.run_path(sys.argv[1]); '
                   'code = namespace["compiler_guard"](sys.argv[2:]); '
                   'raise SystemExit(code)')
        return subprocess.run([sys.executable, '-c', wrapper, str(HELPER), *args],
                              env=env, text=True, capture_output=True)

    def test_nonquery_compile_attempts_never_reach_the_fake_compiler(self):
        attempts = [[], ['Input.lean'], ['-o', 'output.olean', 'Input.lean'],
                    ['--setup', 'setup.json', 'Input.lean'], ['--version', 'Input.lean'],
                    ['--print-prefix', '--version']]
        for args in attempts:
            result = self.invoke(args)
            self.assertEqual(result.returncode, 97, (args, result.stderr))
            self.assertFalse(self.trace.exists(), 'A blocked attempt executed the compiler sentinel')
        rows = [json.loads(line) for line in self.guard_log.read_text().splitlines()]
        self.assertEqual([row['args'] for row in rows], attempts)
        self.assertTrue(all(row['blocked'] is True for row in rows))

    def test_only_singleton_identity_queries_can_execute_the_sentinel(self):
        queries = [['--version'], ['--print-prefix'], ['--githash']]
        for args in queries:
            result = self.invoke(args)
            self.assertEqual(result.returncode, 0, (args, result.stderr))
        self.assertEqual([json.loads(line) for line in self.trace.read_text().splitlines()], queries)
        rows = [json.loads(line) for line in self.guard_log.read_text().splitlines()]
        self.assertEqual([row['args'] for row in rows], queries)
        self.assertTrue(all(row['blocked'] is False for row in rows))


class SmallEvidencePackagingTests(unittest.TestCase):
    """Exercise live source_binding/package with a committed miniature Git repo."""

    def setUp(self):
        base = '/private/tmp' if Path('/private/tmp').is_dir() else '/tmp'
        temporary = tempfile.TemporaryDirectory(prefix='given-boundary-probe-package-', dir=base)
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()
        self.repo = self.root / 'repo'
        self.repo.mkdir()
        original = HELPER.parents[2]
        names = [*probe.CONTROLS, *probe.CONFIG_SHA,
                 *(module.replace('.', '/') + '.lean' for module in (*probe.TARGETS, probe.AUDIT))]
        for name in names:
            source = original / name
            self.assertTrue(source.is_file(), name)
            destination = self.repo / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, destination)
        self.git('init', '-q')
        self.git('add', '.')
        self.git('-c', 'user.name=Packaging fixture', '-c', 'user.email=fixture@example.invalid',
                 'commit', '-qm', 'synthetic exact-source packaging fixture')
        self.source = self.git('rev-parse', 'HEAD')
        self.state = self.repo / probe.STATE
        # All are deliberately outside evidence/. The source-only packer must
        # not include any borrowed namespace or transport payload.
        for name in ['cache/artifacts/forbidden.olean', 'borrowed/old.olean', 'transport/provider.zip']:
            path = self.state / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b'SYNTHETIC BORROWED/ARCHIVE PAYLOAD: MUST NOT BE PACKAGED')

    def git(self, *args):
        return subprocess.check_output(['git', *args], cwd=self.repo,
                                       stderr=subprocess.STDOUT, text=True).strip()

    def result(self, value):
        evidence = self.state / 'evidence'
        evidence.mkdir(exist_ok=True)
        (evidence / 'result.json').write_text(json.dumps(value) + '\n')

    def packet(self, name):
        output = self.root / ('packet-' + name)
        probe.package(self.repo, self.source, output)
        manifest = json.loads((output / 'manifest.json').read_text())
        with tarfile.open(output / 'evidence.tar.gz', 'r:gz') as archive:
            names = archive.getnames()
            self.assertEqual(set(names), {'manifest.json'} | set(manifest['files']))
            self.assertEqual(len(names), len(set(names)))
            self.assertTrue(all(name == 'manifest.json' or name.startswith(('source/', 'probe/'))
                                for name in names))
            self.assertFalse(any(name.endswith(('.olean', '.zip')) for name in names))
        self.assertFalse(manifest['borrowed_outputs_or_archives_included'])
        self.assertFalse(manifest['fresh_owned_compilation'])
        self.assertFalse(manifest['mathematical_acceptance'])
        self.assertEqual(manifest['source_commit'], self.source)
        self.assertEqual(manifest['targets'], list(probe.TARGETS))
        self.assertEqual(manifest['excluded_new_audit'], probe.AUDIT)
        return manifest

    def test_unstarted_packet_never_includes_borrowed_namespace_or_archives(self):
        manifest = self.packet('unstarted')
        self.assertEqual(manifest['result']['status'], 'probe-not-started')
        self.assertIsNone(manifest['result']['lake_exit_code'])
        self.assertFalse(any(name.startswith('probe/') for name in manifest['files']))

    def test_build_required_failed_and_invalidated_packets_remain_honest(self):
        cases = [('build-required', 3), ('probe-failed', 1), ('inputs-invalidated', 0)]
        for status, code in cases:
            with self.subTest(status=status):
                value = {'source_commit': self.source, 'status': status, 'lake_exit_code': code,
                         'fresh_owned_compilation': False, 'mathematical_acceptance': False}
                self.result(value)
                manifest = self.packet(status)
                self.assertEqual(manifest['result'], value)
                self.assertIn('probe/result.json', manifest['files'])

    def test_symlink_evidence_is_rejected(self):
        evidence = self.state / 'evidence'
        evidence.mkdir()
        (evidence / 'linked.log').symlink_to(self.repo / 'tools/lean/ci.py')
        output = self.root / 'rejected-symlink'
        with self.assertRaisesRegex(ValueError, 'Linked evidence payload'):
            probe.package(self.repo, self.source, output)
        self.assertFalse(output.exists())

    def test_result_from_another_source_is_rejected(self):
        self.result({'source_commit': '0' * 40, 'status': 'build-required', 'lake_exit_code': 3})
        output = self.root / 'rejected-result-source'
        with self.assertRaisesRegex(ValueError, 'another consumer source'):
            probe.package(self.repo, self.source, output)
        self.assertFalse(output.exists())

    def test_changed_tracked_control_and_owned_source_are_rejected(self):
        names = [probe.HELPER, probe.TARGETS[0].replace('.', '/') + '.lean']
        for index, name in enumerate(names):
            path = self.repo / name
            original = path.read_bytes()
            path.write_bytes(original + b'\n# SYNTHETIC UNCOMMITTED CHANGE\n')
            output = self.root / ('rejected-edited-source-' + str(index))
            try:
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'Changed control/source'):
                    probe.package(self.repo, self.source, output)
                self.assertFalse(output.exists())
            finally:
                path.write_bytes(original)


if __name__ == '__main__':
    unittest.main()
