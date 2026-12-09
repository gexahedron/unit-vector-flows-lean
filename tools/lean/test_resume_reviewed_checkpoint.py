import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location('reviewed_resume', Path(__file__).with_name('resume_reviewed_checkpoint.py'))
resume = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = resume
SPEC.loader.exec_module(resume)


class ReviewedResumeTests(unittest.TestCase):
    def setUp(self):
        self.env = {'REVIEWED_CHECKPOINT_RUN': '123', 'REVIEWED_CHECKPOINT_ATTEMPT': '2',
                    'REVIEWED_CHECKPOINT_SOURCE': 'a' * 40,
                    'REVIEWED_CHECKPOINT_WORKFLOW': '.github/workflows/scoped-proof.yml',
                    'REVIEWED_CHECKPOINT_SHA256': 'b' * 64,
                    'GITHUB_REPOSITORY': resume.REPOSITORY,
                    'GITHUB_EVENT_NAME': 'workflow_dispatch', 'GITHUB_REF': 'refs/heads/main',
                    'GITHUB_WORKFLOW_REF': resume.REPOSITORY + '/.github/workflows/lean-ci.yml@refs/heads/main'}
        self.pins = resume.read_pins(self.env)
        repo = {'full_name': resume.REPOSITORY, 'id': resume.REPOSITORY_ID}
        self.run = {'id': 123, 'run_attempt': 2, 'head_sha': 'a' * 40,
                    'path': self.pins.workflow, 'status': 'completed', 'conclusion': 'failure',
                    'event': 'pull_request', 'repository': repo, 'head_repository': repo}
        self.artifact = {'id': 456, 'name': 'lean-checkpoint-2', 'expired': False,
                         'size_in_bytes': 12345, 'digest': 'sha256:' + 'c' * 64,
                         'workflow_run': {'id': 123, 'head_sha': 'a' * 40,
                                          'repository_id': resume.REPOSITORY_ID,
                                          'head_repository_id': resume.REPOSITORY_ID}}
        self.identity = {'schema': resume.ci.SCHEMA, 'test_identity': 'same ABI'}
        self.marker = {'schema': resume.ci.SCHEMA, 'identity': self.identity,
                       'source_commit': 'a' * 40, 'acceptance': 'cache-and-progress-only',
                       'files_sha256': {}, 'producer': {
                           'GITHUB_REPOSITORY': resume.REPOSITORY, 'GITHUB_RUN_ID': '123',
                           'GITHUB_RUN_ATTEMPT': '2', 'GITHUB_EVENT_NAME': 'pull_request',
                           'GITHUB_SHA': 'd' * 40, 'GITHUB_WORKFLOW_SHA': 'd' * 40}}

    def test_existing_unpinned_workflow_remains_a_noop(self):
        with patch.dict(resume.os.environ, {}, clear=True), patch.object(resume.ci, 'output') as network:
            with patch.object(sys, 'argv', ['resume_reviewed_checkpoint.py']):
                resume.main()
            network.assert_not_called()

    def test_pins_are_complete_and_do_not_accept_shell_or_path_input(self):
        for field in ('RUN', 'ATTEMPT', 'SOURCE', 'WORKFLOW', 'SHA256'):
            for invalid in ('', '1; echo injected', '$(touch /tmp/injected)', '../wrong.yml'):
                env = self.env | {'REVIEWED_CHECKPOINT_' + field: invalid}
                with self.subTest(field=field, invalid=invalid), self.assertRaises(ValueError):
                    resume.read_pins(env)

    def test_wrong_consumer_is_rejected_before_network(self):
        for key, invalid in [('GITHUB_REF', 'refs/heads/topic'),
                             ('GITHUB_EVENT_NAME', 'pull_request_target'),
                             ('GITHUB_REPOSITORY', 'elsewhere/repo'),
                             ('GITHUB_WORKFLOW_REF', resume.REPOSITORY + '/.github/workflows/other.yml@refs/heads/main')]:
            with self.subTest(key=key), patch.dict(resume.os.environ, self.env | {key: invalid}, clear=True), patch.object(resume.ci, 'output') as network:
                with self.assertRaises(ValueError):
                    resume.restore_reviewed(Path('/unused'), Path('/unused'), self.pins)
                network.assert_not_called()

    def test_completed_failed_progress_and_pr_merge_identity_are_supported(self):
        resume.validate_run(self.run, self.pins)
        resume.validate_artifact({'total_count': 1, 'artifacts': [self.artifact]}, self.pins, self.run)
        resume.validate_marker(self.marker, self.pins, self.run, self.identity)
        self.assertNotEqual(self.marker['producer']['GITHUB_SHA'], self.pins.source)

    def test_default_pr_merge_checkout_is_bound_to_the_api_head(self):
        run = self.run | {'head_sha': 'e' * 40}
        commit = {'sha': self.pins.source, 'parents': [{'sha': 'e' * 40}, {'sha': 'f' * 40}]}
        resume.validate_run(run, self.pins)
        resume.validate_pr_merge_source(commit, run, self.pins)
        marker = self.marker | {'producer': self.marker['producer'] | {'GITHUB_SHA': self.pins.source}}
        resume.validate_marker(marker, self.pins, run, self.identity)
        artifact = self.artifact | {'workflow_run': self.artifact['workflow_run'] | {'head_sha': run['head_sha']}}
        resume.validate_artifact({'total_count': 1, 'artifacts': [artifact]}, self.pins, run)
        for invalid in [commit | {'sha': 'f' * 40},
                        commit | {'parents': [{'sha': 'f' * 40}, {'sha': 'd' * 40}]},
                        commit | {'parents': commit['parents'] + [{'sha': 'd' * 40}]}]:
            with self.assertRaises(ValueError):
                resume.validate_pr_merge_source(invalid, run, self.pins)
        with self.assertRaises(ValueError):
            resume.validate_marker(self.marker, self.pins, run, self.identity)

    def test_run_metadata_must_match_each_reviewed_pin(self):
        for key, invalid in [('id', 124), ('run_attempt', 1), ('head_sha', 'not-an-exact-commit'),
                             ('path', '.github/workflows/other.yml'), ('status', 'in_progress'),
                             ('event', 'pull_request_target'), ('conclusion', 'startup_failure'),
                             ('head_repository', {'full_name': 'fork/repo', 'id': 1})]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                resume.validate_run(self.run | {key: invalid}, self.pins)

    def test_artifact_must_be_unique_current_and_from_the_pinned_source(self):
        bad = [self.artifact | {'expired': True}, self.artifact | {'name': 'lean-checkpoint-1'},
               self.artifact | {'workflow_run': self.artifact['workflow_run'] | {'head_sha': 'e' * 40}},
               self.artifact | {'workflow_run': self.artifact['workflow_run'] | {'repository_id': 1}},
               self.artifact | {'size_in_bytes': 9 * 1024**3}]
        for artifact in bad:
            with self.subTest(artifact=artifact), self.assertRaises(ValueError):
                resume.validate_artifact({'total_count': 1, 'artifacts': [artifact]}, self.pins, self.run)
        for listing in [{'total_count': 2, 'artifacts': [self.artifact]},
                        {'total_count': 2, 'artifacts': [self.artifact, self.artifact]}]:
            with self.assertRaises(ValueError):
                resume.validate_artifact(listing, self.pins, self.run)

    def test_marker_source_producer_and_abi_are_bound(self):
        for invalid in [self.marker | {'source_commit': 'e' * 40},
                        self.marker | {'identity': {'different': 'ABI'}},
                        self.marker | {'producer': self.marker['producer'] | {'GITHUB_RUN_ID': '124'}},
                        self.marker | {'producer': self.marker['producer'] | {'GITHUB_EVENT_NAME': 'push'}}]:
            with self.assertRaises(ValueError):
                resume.validate_marker(invalid, self.pins, self.run, self.identity)
        main_run = self.run | {'event': 'push'}
        main_marker = self.marker | {'producer': self.marker['producer'] | {'GITHUB_EVENT_NAME': 'push'}}
        with self.assertRaises(ValueError):
            resume.validate_marker(main_marker, self.pins, main_run, self.identity)

    def test_explicit_archive_digest_precedes_marker_or_common_restore(self):
        with tempfile.TemporaryDirectory() as name:
            archive = Path(name) / 'checkpoint.tar.gz'
            archive.write_bytes(b'not even a tar archive')
            with self.assertRaisesRegex(ValueError, 'explicit reviewed SHA256'):
                resume.read_verified_marker(archive, self.pins, self.run, self.identity)

    def test_valid_marker_still_uses_common_inventory_and_member_checks(self):
        with tempfile.TemporaryDirectory() as name:
            root = Path(name)
            payload = b'cached output'
            self.marker['files_sha256'] = {'cache/' + resume.ci.abi_key(self.identity) + '/entry': hashlib.sha256(payload).hexdigest()}
            for corrupt in (False, True):
                archive = root / ('bad.tar.gz' if corrupt else 'good.tar.gz')
                with tarfile.open(archive, 'w:gz') as tar:
                    raw = json.dumps(self.marker).encode()
                    item = tarfile.TarInfo('checkpoint.json'); item.size = len(raw)
                    tar.addfile(item, io.BytesIO(raw))
                    data = b'corrupt data' if corrupt else payload
                    item = tarfile.TarInfo(next(iter(self.marker['files_sha256']))); item.size = len(data)
                    tar.addfile(item, io.BytesIO(data))
                pins = resume.Pins(self.pins.run, self.pins.attempt, self.pins.source,
                                   self.pins.workflow, resume.ci.digest(archive))
                resume.read_verified_marker(archive, pins, self.run, self.identity)
                state = root / ('bad-state' if corrupt else 'good-state'); state.mkdir()
                with patch.object(resume.ci, 'identity', return_value=self.identity):
                    if corrupt:
                        with self.assertRaisesRegex(ValueError, 'checksum mismatch'):
                            resume.ci.restore(root, state, archive, pins.sha256)
                    else:
                        resume.ci.restore(root, state, archive, pins.sha256)
                        self.assertEqual((state / next(iter(self.marker['files_sha256']))).read_bytes(), payload)


if __name__ == '__main__':
    unittest.main()
