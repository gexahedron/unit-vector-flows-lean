#!/usr/bin/env python3
"""Check exact integration ancestry/tree and immutable native source identity."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

BASE = 'cd1598997c9a2424672a254c4079ef8789996640'
COMPILED = 'e5c73b8dd1ce617983554552d2610fa97e990345'
CHECKPOINT = '5a82515527aa267e8621454be7e5471f950d5a36'
EVIDENCE = '0364cf8b7e03b7c85b85f1efd2cfc10b426c18b3'
HISTORICAL_MAIN = '3b140f25c19b00b2156d21ca736dd4842cf9663c'
MAIN = '128d6329c6db6250fc07e3546c201da1d8768262'
INTEGRATION = '956d649fb441766db2d227131798b1e23999f323'
HISTORICAL_INPUT = '26bd5f0291df5e7fb1aa624e8711b938b8a56291'
INPUT = '50f2ea3f66a0060104d62bc20ee336ff7e37d478'
PREFIX = 'docs/validation/continuation-physical-jets-application-a822/'
HELPER = PREFIX + 'final-review/review_hosted_evidence_a822_v4_projection_view.py'
HELPER_SHA = '956bbcc5466972cf7f6f750b6aebc06dddc8b28a63196bdac6cdb89e8324f9f2'
CLOSURE_SHA = 'd65e1f4858b66d69c9556b75012de13b24c05a6211060b2b746576bd3f9a24c2'
BLUEPRINT = {
    'blueprint/milestones.json',
    'blueprint/atomic/catalogue.json',
    'blueprint/evidence/complete-source-audit.json',
    'blueprint/index.html',
    'blueprint/dependency_graph.svg',
}
PINNED_TREES = {
    COMPILED: '3265e65c6b0e1fd2b00ee6911ec033ccd0e27f2a',
    CHECKPOINT: 'c7b72ed25f2e3b1beeab73694b4060bb5553ed3f',
    EVIDENCE: '180673dc596e6904eb6edd81e0efd0a74023572a',
    HISTORICAL_MAIN: '60e8d3de2d0e840474612bbd713242a4cc539431',
    MAIN: '2d7cf1caa800c8f7bb397d8b79bb51d874ce8927',
    INTEGRATION: '279585f6b86d5db35f7e0ae1e4b672d3c7d6447c',
    HISTORICAL_INPUT: 'd0ecf27fd93bf47a108789b2714002c60c8c2f5c',
    INPUT: '165707300146a56bab365614b00c8a30921c44bc',
}
DURABILITY = {
    PREFIX + 'durability-review/readable-evidence-durability-review-v4.json':
        '94567a25130fc09bba1928591319bfb196c92997',
    PREFIX + 'durability-review/readable-evidence-durability-review-v4.md':
        'b2c2064cc2225a592fd5d51ffed2d79116827f04',
    PREFIX + 'durability-review/published-readable-tree-bundle-v4.json':
        'ef9eb2786be954ac9638de18e4874d206858bebb',
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(',', ':')).encode()


def run(args):
    repo = Path(args.repo).resolve()
    output = Path(args.report).resolve()
    require(not output.is_relative_to(repo), 'Report must be outside source checkout')
    require(re.fullmatch(r'[0-9a-f]{40}', args.candidate),
            'Candidate must be an immutable SHA')
    env = {**os.environ, 'GIT_NO_LAZY_FETCH': '1', 'GIT_OPTIONAL_LOCKS': '0'}

    def git(*words):
        return subprocess.check_output(['git', '-C', str(repo), *words], env=env)

    def tree(rev):
        result = {}
        for row in git('ls-tree', '-r', '-z', rev).split(b'\0'):
            if row:
                meta, path = row.split(b'\t', 1)
                mode, kind, object_id = meta.decode().split()
                result[path.decode()] = {'mode': mode, 'type': kind, 'sha': object_id}
        return result

    def delta(before, after):
        return sorted(p for p in before.keys() | after.keys()
                      if before.get(p) != after.get(p))

    def parents(rev):
        return git('rev-list', '--parents', '-n', '1', rev).decode().split()[1:]

    require(git('rev-parse', args.candidate + '^{commit}').decode().strip()
            == args.candidate, 'Candidate resolution changed')
    for commit, expected in PINNED_TREES.items():
        require(git('rev-parse', commit + '^{tree}').decode().strip() == expected,
                'Pinned tree mismatch: ' + commit)
    require(parents(INTEGRATION) == [EVIDENCE, HISTORICAL_MAIN],
            'Original integration parent chain changed')
    require(parents(HISTORICAL_INPUT) == [INTEGRATION],
            'Historical readable-evidence child parent changed')
    require(parents(INPUT) == [HISTORICAL_INPUT, MAIN],
            'Latest-main integration parent chain changed')
    require(parents(args.candidate) == [INPUT],
            'Expected one-parent metadata child of the reviewed INPUT')
    git('merge-base', '--is-ancestor', MAIN, args.candidate)
    git('merge-base', '--is-ancestor', EVIDENCE, args.candidate)

    original, checkpoint, evidence, historical, current, integrated, previous, prepared, actual = [
        tree(r) for r in
        (BASE, CHECKPOINT, EVIDENCE, HISTORICAL_MAIN, MAIN, INTEGRATION,
         HISTORICAL_INPUT, INPUT, args.candidate)]
    original_paths = delta(original, checkpoint)
    require(len(original_paths) == 139, 'Original reviewed branch inventory changed')
    require(all(p not in original and p in checkpoint for p in original_paths),
            'Original branch is not additions only')
    original_entries = [{'path': p, **checkpoint[p]} for p in original_paths]
    require(sha(canonical(original_entries)) ==
            'a6d51a2bcb466430ceafe0e90d8cd1c65a0e52efb67d531130d268c36874f60e',
            'Exact original 139-entry inventory differs')
    documentation_paths = delta(checkpoint, evidence)
    require(len(documentation_paths) == 74 and
            all(p not in checkpoint and p in evidence and p.startswith(PREFIX)
                for p in documentation_paths),
            'Durable 74-readable-record delta differs')
    branch_paths = delta(original, evidence)
    require(len(branch_paths) == 213 and
            all(p not in original and p in evidence for p in branch_paths),
            'Expected complete 213-entry evidence branch additions')
    for p in branch_paths:
        require(evidence[p]['type'] == 'blob' and
                evidence[p]['mode'] in ('100644', '100755'),
                'Unexpected branch object kind: ' + p)

    main_changes = set(delta(original, current))
    conflicts = [p for p in branch_paths if p in main_changes
                 and current.get(p) != evidence.get(p)]
    require(not conflicts, 'Peer-path conflict: ' + repr(conflicts))
    expected_integration = dict(historical)
    expected_integration.update({p: evidence[p] for p in branch_paths})
    require(integrated == expected_integration,
            'Published integration tree does not preserve exact main plus branch')
    require(set(delta(integrated, previous)) == set(DURABILITY),
            'Readable-evidence child changed anything outside its three records')
    for p, object_id in DURABILITY.items():
        require(p not in integrated and previous[p] ==
                {'mode': '100644', 'type': 'blob', 'sha': object_id},
                'Readable durability record identity differs: ' + p)
    expected_previous = dict(integrated)
    expected_previous.update({p: {'mode': '100644', 'type': 'blob', 'sha': h}
                              for p, h in DURABILITY.items()})
    require(previous == expected_previous,
            'Historical input differs outside exact durability additions')
    expected_input = dict(current)
    expected_input.update({p: evidence[p] for p in branch_paths})
    expected_input.update({p: {'mode': '100644', 'type': 'blob', 'sha': h}
                           for p, h in DURABILITY.items()})
    require(prepared == expected_input,
            'Latest input must preserve exact latest main plus all 216 branch additions')
    require(set(delta(current, prepared)) == set(branch_paths) | set(DURABILITY)
            and len(delta(current, prepared)) == 216,
            'Expected complete 216-addition input relative to main')

    require(set(delta(prepared, actual)) == BLUEPRINT,
            'Candidate changed anything other than exactly five blueprint files')
    for p in BLUEPRINT:
        require(p in prepared and p in actual and actual[p]['type'] == 'blob'
                and actual[p]['mode'] == '100644',
                'Invalid blueprint tree entry: ' + p)
    require(set(delta(current, actual)) ==
            set(branch_paths) | set(DURABILITY) | BLUEPRINT
            and len(delta(current, actual)) == 221,
            'Actual main delta is not 216 additions plus five blueprint edits')
    require(actual['blueprint/coordination.md'] == current['blueprint/coordination.md'],
            'Latest peer coordination was overwritten')

    helper_bytes = git('show', EVIDENCE + ':' + HELPER)
    require(sha(helper_bytes) == HELPER_SHA,
            'Durable source-only helper identity changed')
    namespace = {'__name__': 'source_only_integration_check', '__file__': HELPER}
    exec(compile(helper_bytes, HELPER, 'exec'), namespace)
    reader = namespace['GitSources'](repo)
    try:
        namespace['PROOF'] = COMPILED
        reference = namespace['source_expectations'](reader)
        config_paths = tuple(namespace['CONFIGS']) + tuple(namespace['HELPERS'])
        reference_configs = {p: reader.sha(COMPILED, p) for p in config_paths}
        namespace['PROOF'] = args.candidate
        candidate = namespace['source_expectations'](reader)
        candidate_configs = {p: reader.sha(args.candidate, p) for p in config_paths}
    finally:
        reader.close()
    require(reference['project_source_count'] ==
            candidate['project_source_count'] == 3314,
            'Native source closure count changed')
    require(reference['source_closure_commitment_sha256'] ==
            candidate['source_closure_commitment_sha256'] == CLOSURE_SHA,
            'Native source closure commitment changed')
    for key in ('source_sha256', 'core_source_sha256', 'implementation_roots',
                'audit_roots', 'owned_roots', 'required_public', 'contract_names',
                'dependency_fields', 'manifest_sha256', 'audit_source_sha256'):
        require(reference[key] == candidate[key], 'Source contract changed: ' + key)
    require(reference_configs == candidate_configs,
            'Checker/toolchain/config identities changed')
    report = {
        'schema': 'jain-a822-actual-integration-source-tree-check-v3',
        'status': 'actual-tree-and-source-identity-passed',
        'main_commit': MAIN, 'historical_main_commit': HISTORICAL_MAIN,
        'evidence_commit': EVIDENCE, 'historical_input_commit': HISTORICAL_INPUT,
        'integration_commit': INTEGRATION, 'input_commit': INPUT,
        'compiled_proof_commit': COMPILED,
        'candidate_commit': args.candidate, 'candidate_tree': candidate['proof_tree'],
        'candidate_parents': parents(args.candidate),
        'integration_parents': parents(INTEGRATION),
        'historical_input_parents': parents(HISTORICAL_INPUT),
        'input_parents': parents(INPUT),
        'complete_branch_entries': len(branch_paths),
        'durability_record_blobs': DURABILITY,
        'main_delta_entries': len(delta(current, actual)),
        'complete_branch_inventory_sha256': sha(canonical([
            {'path': p, **evidence[p]} for p in branch_paths])),
        'blueprint_blob_ids': {p: actual[p] for p in sorted(BLUEPRINT)},
        'latest_coordination_blob': actual['blueprint/coordination.md'],
        'project_source_count': 3314, 'source_closure_commitment_sha256': CLOSURE_SHA,
        'configuration_and_checker_sha256': candidate_configs,
        'old_core_source_sha256': candidate['core_source_sha256'],
        'manifest_sha256': candidate['manifest_sha256'],
        'audit_source_sha256': candidate['audit_source_sha256'],
        'source_helper_sha256': HELPER_SHA,
        'checker_script_sha256': sha(Path(__file__).read_bytes()),
        'new_Lean_compilation_or_mathematical_acceptance_claimed': False,
        'source_identity_transfers_previously_reviewed_compiler_evidence_only': True,
        'full_raw_Git_archive_replica_acceptance_claimed': False,
        'required_separate_gate':
            'Unchanged commit-based scope guard and reviewed replay/output facts',
        'git_writes_or_binary_transfer_performed_by_this_checker': False,
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({k: report[k] for k in (
        'status', 'candidate_commit', 'candidate_tree',
        'project_source_count', 'source_closure_commitment_sha256')}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True)
    parser.add_argument('--candidate', required=True)
    parser.add_argument('--report', required=True)
    run(parser.parse_args())
