#!/usr/bin/env python3
"""After first integration, retain the separate PR26 coherent-escape claim.

This changes only one coordination paragraph. It never grants second-epoch
acceptance, changes action metadata, or alters the frozen first integrator.
Default prints the precise proposed paragraph; --apply writes only coordination.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

FIRST_PROOF = '606d2ee896863f8fd3dd06431d2fc5ab3e766b1f'
FIRST_VERIFIER = 'bd949fd7d3c2160a64932dc0a3543e0b73dc960fdc9d9aa85a92d0ddb6a895fe'
ACTION = 'collar-coverage--trine-coherent-compact-escape'
CLAIM_MARKER = 'PR #24; generic support RELEASED; same-family attachment CLAIMED in PR #26'
PENDING = f'`{ACTION}` remains Open pending strict acceptance of the literal same-C attachment in PR #26.'
ACTIVE_NOTE = (
    'Active PR #26 attachment: `NativeTrineCoherentEscape.lean` applies the actual '
    '`TrineCoherentCorrectionFamily` through its literal regional projection. '
    'This continuing claim covers compact escape only; the adjacent coherent '
    'nonstationarity action remains outside this claim. No second-epoch compiler '
    'acceptance is claimed in this first-proof release record.')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main(args):
    repo = args.repo.resolve()
    require(re.fullmatch(r'[0-9a-f]{40}', args.expected_head) is not None, 'Supply the current reviewed integration HEAD')
    def head():
        return subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    require(head() == args.expected_head, 'Integration HEAD differs')
    def path(relative):
        result = repo / relative
        require(not result.is_symlink() and result.resolve().is_relative_to(repo), 'Unexpected symlink/path escape')
        return result
    receipt_raw = path('blueprint/evidence/native-trine-regional-escape.json').read_bytes()
    receipt = json.loads(receipt_raw)
    require(receipt['status'] == 'strict-compiler-and-independent-artifact-review-passed'
            and receipt['proofSourceCommit'] == FIRST_PROOF and receipt['verifierSha256'] == FIRST_VERIFIER
            and receipt['blueprintStatusChanges'] == [], 'First generic proof integration has not been accepted')
    accepted_raw = path('blueprint/evidence/native-trine-regional-escape/accepted-artifact-review.json').read_bytes()
    accepted = json.loads(accepted_raw)
    require(sha(accepted_raw) == receipt['artifactReviewSha256']
            and accepted['status'] == 'packet-pass-provider-success-authenticated'
            and accepted['proof_source_commit'] == FIRST_PROOF
            and accepted['reviewer_script_sha256'] == FIRST_VERIFIER,
            'First accepted full-artifact record differs')
    coordination = path('blueprint/coordination.md')
    before = coordination.read_bytes()
    paragraphs = before.decode().split('\n\n')
    indices = [i for i, paragraph in enumerate(paragraphs)
               if paragraph.startswith('Completed Codex local-S regional compact-escape lane')
               and 'session `ecb52`' in paragraph and 'PR #24; claim RELEASED' in paragraph
               and FIRST_PROOF in paragraph and f'`{ACTION}`' in paragraph]
    require(len(indices) == 1, 'Expected exactly the generated first-proof release paragraph')
    index = indices[0]
    old = paragraphs[index]
    require(CLAIM_MARKER not in old and ACTIVE_NOTE not in old, 'Continuing claim already recorded')
    old_pending = f'`{ACTION}` remains Open until the actual coherent C is constructed and literally attached.'
    require(old.count('PR #24; claim RELEASED') == 1 and old.count(old_pending) == 1,
            'The frozen first-release wording differs; inspect it before patching')
    revised = old.replace('PR #24; claim RELEASED', CLAIM_MARKER).replace(old_pending, PENDING)
    revised += ' ' + ACTIVE_NOTE
    paragraphs[index] = revised
    after = '\n\n'.join(paragraphs).encode()
    before_other = before.decode().split('\n\n'); before_other.pop(index)
    after_other = after.decode().split('\n\n'); after_other.pop(index)
    require(before_other == after_other, 'Another coordination paragraph changed')
    plan = {
        'scope': 'Coordination only: generic support released, literal same-C attachment still actively claimed in PR26.',
        'first_proof_source_commit': FIRST_PROOF, 'head': args.expected_head,
        'path': 'blueprint/coordination.md', 'before_sha256': sha(before), 'after_sha256': sha(after),
        'proposed_paragraph': revised, 'second_epoch_acceptance': False,
        'action_metadata_changed': False, 'other_claims_changed': False,
    }
    print(json.dumps(plan, ensure_ascii=False, indent=2))
    if not args.apply:
        return
    require(head() == args.expected_head and coordination.read_bytes() == before,
            'HEAD or coordination changed after planning')
    temporary = coordination.with_name('coordination.md.ecb52-coherent-claim-tmp')
    require(not temporary.exists(), 'Refusing to overwrite an existing claim temporary')
    try:
        with temporary.open('xb') as stream:
            stream.write(after)
        os.replace(temporary, coordination)
    finally:
        if temporary.exists():
            temporary.unlink()
    require(coordination.read_bytes() == after, 'Coordination write differs')
    print('Preserved the continuing coherent-escape claim; no action metadata, compiler acceptance or publication changed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path('/workspace/scratch/ecb52ac89d85/unit-vector-flows-lean'))
    parser.add_argument('--expected-head', required=True)
    parser.add_argument('--apply', action='store_true')
    main(parser.parse_args())
