#!/usr/bin/env python3
"""Pin the second proof; produce uploads only after the first exact cache is saved.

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
HOSTED = BUILD / 'hosted-continuity-v3'
SCRIPTS = HOSTED / '.github/scripts/trine-native-continuity-v3'
NAMES = (
    'NativeTrineRegionalContinuityTube', 'NativeTrineRegionalContinuity',
    'NativeTrineRegionalContinuityFamily', 'NativeTrineRegionalContinuityLocal',
    'NativeTrineCoherentEscape', 'NativeTrineCoherentContinuity',
    'NativeTrineRegionalContinuityAudit',
)
TARGETS = ['JainFirst.Pairwise.' + name for name in NAMES]
FIRST_PROOF = '606d2ee896863f8fd3dd06431d2fc5ab3e766b1f'
FIRST_HELPER = '680eddf4bf6fe5e58ee7b9fb815a4526b3a94be4'
FIRST_RUN = 47674423862
FIRST_ATTEMPT = 1
FIRST_CACHE = 'trine-compact-escape-v2-linux-x64-ecb52-run-47674423862-attempt-1'
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
BASELINE = '1cabafaff1e8a0c9833e419511dd08a774218a27'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main(args):
    require(args.commit == '01e465eda0c94ca14b9d1b09c4b5859253b012e9', 'This successor is frozen to the corrected second proof')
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
        'scope': 'Four original regional native-continuity implementations, two literal coherent-family escape/continuity consumers and one exhaustive actual-origin audit, freshly strict on this immutable source; six implementation origins and twenty-four required public heads (twenty theorems and four definitions) across the original and producer namespaces. The coherent producer retains its sliced-inverse premise.',
    }
    observation = None
    if args.checkpoint_provider:
        provider_bytes = args.checkpoint_provider.read_bytes()
        provider = json.loads(provider_bytes)
        require(provider['authentication'] == 'independently-read-through-github-connector',
                'Checkpoint provider metadata must be independently read')
        run, job = provider['run'], provider['job']
        require(run['id'] == FIRST_RUN and run['run_attempt'] == FIRST_ATTEMPT
                and run['head_sha'] == FIRST_HELPER and run['event'] == 'pull_request'
                and run['status'] == 'completed' and run['conclusion'] == 'success',
                'The first exact proof run has not completed successfully')
        require(job['run_id'] == FIRST_RUN and job['run_attempt'] == FIRST_ATTEMPT and job['head_sha'] == FIRST_HELPER
                and job['status'] == 'completed' and job['conclusion'] == 'success'
                and all(step['conclusion'] == 'success' for step in job['steps']),
                'The first exact proof job has not completed successfully')
        saves = [step for step in job['steps']
                 if step['name'] == "Save progress under this validation PR's own cache key"]
        require(len(saves) == 1 and saves[0]['status'] == 'completed' and saves[0]['conclusion'] == 'success',
                'The exact owned checkpoint save has not succeeded')
        log_bytes = args.checkpoint_job_log.read_bytes()
        require(('Cache saved with key: ' + FIRST_CACHE) in log_bytes.decode(),
                'Job log does not confirm the exact owned checkpoint key')
        spec['checkpoint_key'] = FIRST_CACHE
        # This is the exact marker written by immutable FIRST_HELPER/stamp_cache.py.
        spec['checkpoint_marker'] = {
            'schema': 'trine-compact-escape-exact-source-cache/v2',
            'source_commit': FIRST_PROOF, 'original_baseline_source': BASELINE,
            'compiler_sha256': COMPILER, 'run_id': str(FIRST_RUN), 'run_attempt': str(FIRST_ATTEMPT),
            'scope': 'Per-module receipt and full changed-source replay guards remain mandatory on restoration.',
        }
        observation = {
            'provider_sha256': hashlib.sha256(provider_bytes).hexdigest(),
            'job_log_sha256': hashlib.sha256(log_bytes).hexdigest(),
            'run_id': FIRST_RUN, 'job_id': job['id'], 'checkpoint_key': FIRST_CACHE,
        }
    (SCRIPTS / 'expected-sources.json').write_text(json.dumps(spec, indent=2) + '\n')
    (SCRIPTS / 'targets.txt').write_text('\n'.join(TARGETS) + '\n')
    payload_path = BUILD / 'continuity-v3-hosted-publication.json'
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
        'replaces_workflow': '.github/workflows/trine-compact-escape-validation.yml',
        'preservation': 'First immutable helper commit and first verifier remain untouched; new artifact/cache epoch is trine-native-continuity-v3.',
        'scope': 'Prepared second helper publication only; independent source/helper review and root publication remain required.',
    }
    payload_path.write_text(json.dumps(payload, indent=2) + '\n')
    print(json.dumps({'source_commit': args.commit, 'targets': 7, 'helper_files': len(files_to_publish),
                      'checkpoint_key': FIRST_CACHE, 'publication_ready': True}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('commit')
    parser.add_argument('--checkpoint-provider', type=Path)
    parser.add_argument('--checkpoint-job-log', type=Path)
    main(parser.parse_args())
