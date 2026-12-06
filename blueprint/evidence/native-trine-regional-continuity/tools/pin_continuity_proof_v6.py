#!/usr/bin/env python3
"""Pin the corrected proof and the exact saved failed-v5 per-module progress.

No remote mutation or compiler invocation is performed. Without checkpoint
arguments, this pins only committed proof bytes and leaves publication blocked.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

BASE = Path('/workspace/scratch/ecb52ac89d85')
REPO = BASE / 'unit-vector-flows-lean'
BUILD = BASE / 'build'
HOSTED = BUILD / 'hosted-continuity-v6'
SCRIPTS = HOSTED / '.github/scripts/trine-native-continuity-v6'
NAMES = (
    'NativeTrineRegionalContinuityTube', 'NativeTrineRegionalContinuity',
    'NativeTrineRegionalContinuityFamily', 'NativeTrineRegionalContinuityLocal',
    'NativeTrineCoherentEscape', 'NativeTrineCoherentContinuity',
    'NativeTrineRegionalContinuityAudit',
)
TARGETS = ['JainFirst.Pairwise.' + name for name in NAMES]
PROGRESS_PROOF = 'd010a74756087defeed24f3642741535cae8a0d6'
PROGRESS_HELPER = '00e7143dea3c96d0b27fda49bad4e4a0ba57ecf0'
PROGRESS_RUN = 47680314318
PROGRESS_JOB = 146179592061
PROGRESS_ATTEMPT = 1
PROGRESS_CACHE = 'trine-native-continuity-v5-linux-x64-ecb52-run-47680314318-attempt-1'
PROGRESS_PROVIDER_SHA = '9b26a0baa09d251df55624552cceed75d42c73097702370fcf7cb12a70aa34cb'
PROGRESS_LOG_SHA = 'c1e32d799cd8daeca4b169958578af3a9093dba0ea73fd0bdfbe8bb8c4743aba'
SOURCE_REVIEW = {'file': 'coherent-bridges-and-producer-upstream-discharged.md', 'sha256': 'f724b48ebf359b6b1510c0fcba108cd6accdf8182c8f8e49ac7d6b2086b8187a', 'proof_source_commit': '3ef4622c4de235583424cc1261a04d03568de9b0', 'scope': 'Independent source and statement review only; not compiler or artifact acceptance.'}
PROGRESS_MARKER = {'schema': 'trine-native-continuity-exact-source-cache/v5', 'source_commit': 'd010a74756087defeed24f3642741535cae8a0d6', 'original_baseline_source': '1cabafaff1e8a0c9833e419511dd08a774218a27', 'compiler_sha256': 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00', 'run_id': '47680314318', 'run_attempt': '1', 'scope': 'Per-module receipt and full changed-source replay guards remain mandatory on restoration.'}
PROGRESS_OBSERVATION = {'status': 'failed-run-progress-only-not-acceptance', 'run_id': 47680314318, 'job_id': 146179592061, 'helper_commit': '00e7143dea3c96d0b27fda49bad4e4a0ba57ecf0', 'proof_source_commit': 'd010a74756087defeed24f3642741535cae8a0d6', 'checkpoint_key': 'trine-native-continuity-v5-linux-x64-ecb52-run-47680314318-attempt-1', 'provider_sha256': '9b26a0baa09d251df55624552cceed75d42c73097702370fcf7cb12a70aa34cb', 'job_log_sha256': 'c1e32d799cd8daeca4b169958578af3a9093dba0ea73fd0bdfbe8bb8c4743aba'}
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
BASELINE = '1cabafaff1e8a0c9833e419511dd08a774218a27'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main(args):
    require(args.commit == '3ef4622c4de235583424cc1261a04d03568de9b0', 'This successor is frozen to the corrected second proof')
    require(re.fullmatch(r'[0-9a-f]{40}', args.commit) is not None, 'Expected full immutable proof SHA')
    actual = subprocess.check_output(
        ['git', '-C', str(REPO), 'rev-parse', args.commit + '^{commit}'], text=True).strip()
    require(actual == args.commit, 'Proof object identity differs')
    files = {
        module.replace('.', '/') + '.lean': hashlib.sha256(subprocess.check_output(
            ['git', '-C', str(REPO), 'show', args.commit + ':' + module.replace('.', '/') + '.lean'])).hexdigest()
        for module in TARGETS
    }
    require(bool(args.checkpoint_provider) == bool(args.checkpoint_job_log),
            'Supply both independent provider metadata and the exact saved-job log, or neither')
    spec = {
        'source_commit': args.commit, 'targets': TARGETS, 'audit_module': TARGETS[-1], 'files': files,
        'checkpoint_key': 'UNPINNED', 'checkpoint_marker': {'state': 'UNPINNED'},
        'source_statement_review': SOURCE_REVIEW,
        'scope': 'Four original regional native-continuity implementations, two literal coherent-family escape/continuity consumers and one exhaustive actual-origin audit, freshly strict on this immutable source; six implementation origins and twenty-four required public heads (twenty theorems and four definitions) across the original and producer namespaces. These proofs are parametric consumers of the same C; current-main upstream construction and application statuses are reviewed separately.',
    }
    require(hashlib.sha256((BASE / 'reviews' / SOURCE_REVIEW['file']).read_bytes()).hexdigest() ==
            SOURCE_REVIEW['sha256'], 'Current source/statement review differs')
    observation = None
    if args.checkpoint_provider:
        provider_bytes = args.checkpoint_provider.read_bytes()
        log_bytes = args.checkpoint_job_log.read_bytes()
        require(hashlib.sha256(provider_bytes).hexdigest() == PROGRESS_PROVIDER_SHA and
                hashlib.sha256(log_bytes).hexdigest() == PROGRESS_LOG_SHA,
                'Exact independently observed failed-v5 progress records are required')
        provider = json.loads(provider_bytes)
        require(provider['authentication'] == 'independently-read-through-github-connector',
                'Progress provider metadata must be independently read')
        run, job = provider['run'], provider['job']
        require(run['id'] == PROGRESS_RUN and run['run_attempt'] == PROGRESS_ATTEMPT
                and run['head_sha'] == PROGRESS_HELPER and run['event'] == 'pull_request'
                and run['workflow_id'] == 443076775
                and run['path'] == '.github/workflows/trine-compact-escape-validation.yml'
                and run['head_branch'] == 'codex/trine-compact-escape-verification-20261206-ecb52'
                and run['status'] == 'completed' and run['conclusion'] == 'failure',
                'The checkpoint must be from the exact observed failed-v5 run, never an accepted run claim')
        require(provider['merge_commit_sha'] == '6e9fa31049e07d665ddc1ec0b3a3d8a8beff846d',
                'Predecessor synthetic merge identity differs')
        require(job['id'] == PROGRESS_JOB and job['run_id'] == PROGRESS_RUN
                and job['run_attempt'] == PROGRESS_ATTEMPT and job['head_sha'] == PROGRESS_HELPER
                and job['status'] == 'completed' and job['conclusion'] == 'failure',
                'The progress predecessor job is not the observed failure')
        steps = {step['name']: step for step in job['steps']}
        strict = 'Check every exact owned target freshly and strictly'
        require(len(steps) == len(job['steps']) == 17 and
                all(step['status'] == 'completed' for step in job['steps']) and
                {name for name, step in steps.items() if step['conclusion'] != 'success'} == {strict} and
                steps[strict]['conclusion'] == 'failure', 'Unexpected predecessor failure/step inventory')
        for name in ("Mark only this validation PR's new checkpoint", "Save progress under this validation PR's own cache key"):
            require(steps[name]['conclusion'] == 'success', 'Failed-v5 progress marker/save was not successful')
        log = log_bytes.decode()
        require(log.count('Cache saved with key: ' + PROGRESS_CACHE) == 1, 'Exact progress-cache save absent or ambiguous')
        require('NativeTrineCoherentEscape.lean:59:2: error: Try this:' in log and
                'The goal is a proposition, so `let` is preferred over `letI`.' in log,
                'The exact observed owned compiler diagnostic differs')
        require('NO_MEMORY_RETRY JainFirst.Pairwise.NativeTrineCoherentEscape: Owned strict targets are never automatically retried' in log,
                'The failed owned target must not have received an automatic weaker retry')
        prior_spec = (BUILD / 'hosted-continuity-v5/.github/scripts/trine-native-continuity-v5/expected-sources.json').read_bytes()
        require(hashlib.sha256(prior_spec).hexdigest() == '2ebd699bf54357c69b516ba900a00d2cb2b8b7c5f5f157bcbf1c00fc634f96d7'
                and json.loads(prior_spec)['source_commit'] == PROGRESS_PROOF,
                'Published predecessor source pin differs')
        observation = dict(PROGRESS_OBSERVATION)
        spec.update(checkpoint_key=PROGRESS_CACHE, checkpoint_marker=PROGRESS_MARKER,
                    checkpoint_observation=observation)
        spec['scope'] += ' The exact failed-v5 checkpoint supplies only guarded per-module progress, never proof or artifact acceptance; all seven owned roots remain freshly strict.'
    (SCRIPTS / 'expected-sources.json').write_text(json.dumps(spec, indent=2) + '\n')
    (SCRIPTS / 'targets.txt').write_text('\n'.join(TARGETS) + '\n')
    payload_path = BUILD / 'continuity-v6-hosted-publication.json'
    if observation is None:
        require(not payload_path.exists(), 'A prior upload payload exists; inspect it before changing this pin')
        print(json.dumps({'source_commit': args.commit, 'files': files, 'checkpoint': 'UNPINNED',
                          'publication_ready': False}, indent=2))
        return
    files_to_publish = []
    for path in sorted(HOSTED.rglob('*')):
        if not path.is_file() or path.suffix not in {'.py', '.json', '.txt', '.yml'} or '__pycache__' in path.parts:
            continue
        raw = path.read_bytes()
        files_to_publish.append({'path': str(path.relative_to(HOSTED)),
                                 'sha256': hashlib.sha256(raw).hexdigest(), 'content': raw.decode()})
    payload = {
        'proof_source_commit': args.commit,
        'validation_branch': 'codex/trine-compact-escape-verification-20261206-ecb52',
        'validation_base_branch': 'codex/base-conservation-verification-20261206-33b22',
        'verification_pr': 25, 'files': files_to_publish, 'checkpoint_observation': observation,
        'source_statement_review': SOURCE_REVIEW,
        'replaces_workflow': '.github/workflows/trine-compact-escape-validation.yml',
        'preservation': 'First immutable helper commit and first verifier remain untouched; new artifact/cache epoch is trine-native-continuity-v6.',
        'scope': 'Prepared second helper publication only; independent source/helper review and root publication remain required.',
    }
    payload_path.write_text(json.dumps(payload, indent=2) + '\n')
    print(json.dumps({'source_commit': args.commit, 'targets': 7, 'helper_files': len(files_to_publish),
                      'checkpoint_key': PROGRESS_CACHE, 'publication_ready': True}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('commit')
    parser.add_argument('--checkpoint-provider', type=Path)
    parser.add_argument('--checkpoint-job-log', type=Path)
    main(parser.parse_args())
