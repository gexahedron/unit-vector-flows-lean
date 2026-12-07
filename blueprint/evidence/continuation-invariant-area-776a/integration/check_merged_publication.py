#!/usr/bin/env python3
"""Check a real merge preserves the accepted proof bytes and every peer path.

This verifies Git integration only. The separate mathematical verdict and
native compiler receipts remain the acceptance evidence for the finite scope.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path('/jain-work-776a7921609f/repo')
EVIDENCE = 'blueprint/evidence/continuation-invariant-area-776a'
OWNED = {
    'JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaSides.lean',
    'JainFirst/Pairwise/NativeContinuationEndpointInvariantArea.lean',
    'JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaBranes.lean',
    'JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaApplication.lean',
    'JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaAudit.lean',
    EVIDENCE + '.md',
    'ci/lean/contributions/continuation-invariant-area-20261207-776a.json',
}


def git(*args):
    return subprocess.check_output(['git', '-C', str(ROOT), *args])


def tree(ref):
    result = {}
    for row in git('ls-tree', '-r', '-z', ref).split(b'\0'):
        if row:
            details, path = row.split(b'\t', 1)
            mode, kind, oid = details.decode().split(' ')
            result[path.decode()] = {'mode': mode, 'kind': kind, 'oid': oid}
    return result


def owned(path):
    return path in OWNED or path.startswith(EVIDENCE + '/')


def action_records(value, action):
    if isinstance(value, dict):
        if value.get('id') == action:
            yield value
        for child in value.values():
            yield from action_records(child, action)
    elif isinstance(value, list):
        for child in value:
            yield from action_records(child, action)


def main():
    global ROOT
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo', type=Path, default=Path.cwd())
    ap.add_argument('--merge', required=True)
    ap.add_argument('--publication-head', required=True)
    ap.add_argument('--main-review', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    ROOT = args.repo.resolve()
    parents = git('show', '-s', '--format=%P', args.merge).decode().split()
    if len(parents) != 2 or parents[1] != args.publication_head:
        raise SystemExit('Unexpected merge parents')
    before, topic, merged = map(tree, (parents[0], args.publication_head, args.merge))
    errors = []
    peers = [p for p in set(before) | set(merged) if not owned(p)]
    for path in peers:
        if before.get(path) != merged.get(path):
            errors.append('Peer path changed by our merge: ' + path)
    contribution = [p for p in topic if owned(p)]
    for path in contribution:
        if topic[path] != merged.get(path):
            errors.append('Published contribution changed during merge: ' + path)
    extra_owned = [p for p in merged if owned(p) and p not in topic]
    errors.extend('Unexpected owned merge path: ' + p for p in extra_owned)
    context = json.loads(git('show', args.publication_head + ':' + EVIDENCE +
                            '/build-certificate/manifest.json'))['context']
    review_bytes = args.main_review.read_bytes()
    main_review = json.loads(review_bytes)
    if not (main_review.get('schema') == 'continuation-invariant-area-main-closure-compatibility/v1'
            and main_review.get('status') == 'passed'
            and main_review.get('errors') == []
            and main_review.get('incoming_commit') == parents[0]
            and main_review.get('proof_source_commit') == context['proof_source_commit']):
        raise SystemExit('A passed exact compatibility review for the actual main parent is required')
    proof_sources = {}
    for path, digest in context['source_sha256'].items():
        actual = hashlib.sha256(git('show', args.merge + ':' + path)).hexdigest()
        proof_sources[path] = {'expected_sha256': digest, 'actual_sha256': actual,
                               'matched': actual == digest}
        if actual != digest:
            errors.append('Accepted source changed during merge: ' + path)
    predicted = git('merge-tree', '--write-tree', parents[0],
                    args.publication_head).decode().splitlines()[0]
    actual_tree = git('rev-parse', args.merge + '^{tree}').decode().strip()
    if actual_tree != predicted:
        errors.append('Actual merge tree differs from the clean Git merge preview')
    actions = {}
    statement = ('Identify the relative class of the same actual strip after the '
                 'full-product boundary collar and endpoint caps.')
    for path in ('blueprint/atomic/catalogue.json', 'blueprint/milestones.json'):
        records = list(action_records(json.loads(git('show', args.merge + ':' + path)),
                                      context['original_action']))
        if len(records) != 1 or records[0].get('status') != 'open' or records[0].get('statement') != statement:
            errors.append('Original action statement or Open status changed: ' + path)
        actions[path] = records
    result = {
        'schema': 'continuation-invariant-area-merged-source-verification/v1',
        'status': 'passed' if not errors else 'failed',
        'merge_commit': args.merge, 'merge_tree': actual_tree,
        'predicted_merge_tree': predicted, 'main_parent': parents[0],
        'publication_head': args.publication_head,
        'actual_main_parent_compatibility': {
            'path': str(args.main_review),
            'sha256': hashlib.sha256(review_bytes).hexdigest(),
            'incoming_commit': main_review['incoming_commit'],
        },
        'proof_source_commit': context['proof_source_commit'],
        'unchanged_peer_paths_checked': len(peers),
        'exact_published_contribution_paths_checked': len(contribution),
        'accepted_sources': proof_sources,
        'original_action': context['original_action'],
        'original_action_status_retained': 'Open',
        'actual_action_records': actions,
        'scope': 'Exact merged Git tree and source preservation. The separate certificate retains the actual compiler, artifact, axiom and mathematical reviews.',
        'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'errors': errors,
    }
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({k:result[k] for k in ('status', 'merge_commit', 'main_parent',
          'unchanged_peer_paths_checked', 'exact_published_contribution_paths_checked', 'errors')}))
    return bool(errors)


if __name__ == '__main__':
    raise SystemExit(main())
