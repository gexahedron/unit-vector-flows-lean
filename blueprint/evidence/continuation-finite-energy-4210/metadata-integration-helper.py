#!/usr/bin/env python3
"""Apply the independently accepted, target-only finite-energy metadata update."""
import argparse
import collections
import copy
import hashlib
import json
import pathlib
import re

ACTION = 'continuation-maps--breaking-finite-energy'
NEEDS = [
    'continuation-maps--breaking-coherent-corrections',
    'continuation-maps--breaking-smooth-recovery',
    'continuation-maps--breaking-physical-equation',
]
PREFIX = 'JainFirst/Unconditional/ContinuationFiniteEnergy/'
OUT = 'blueprint/evidence/continuation-finite-energy-4210/'
IMMUTABLE = ['id', 'legacyId', 'title', 'group', 'paper', 'paperLabel',
             'statement', 'assumptions', 'needs']
FROZEN = ['blueprint/frozen.json', 'blueprint/frozen_layout.json',
          'blueprint/layout_areas.json', 'blueprint/frozen.lock.json',
          'blueprint/template.html']


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read(path):
    return json.loads(path.read_text())


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')


def digest(node):
    generated = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
    return sha(json.dumps({k: v for k, v in node.items() if k not in generated},
                          ensure_ascii=False, sort_keys=True).encode())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', required=True, type=pathlib.Path)
    parser.add_argument('--verification', required=True, type=pathlib.Path)
    parser.add_argument('--acceptance', required=True, type=pathlib.Path)
    parser.add_argument('--parsed-audit', required=True, type=pathlib.Path)
    args = parser.parse_args()
    root = args.repo
    verification = read(args.verification)
    acceptance = read(args.acceptance)
    assert verification['result'] == 'original-scoped-common-checker-evidence-reviewed'
    assert acceptance['result'] == 'accepted-original-regional-implication-conditional-application'
    assert acceptance['action'] == ACTION
    assert acceptance['original_needs'] == NEEDS
    assert acceptance['source_head'] == verification['source']['producer_head']
    assert acceptance['verification_sha256'] == sha(args.verification.read_bytes())
    assert acceptance['parsed_audit_sha256'] == sha(args.parsed_audit.read_bytes())
    assert acceptance['independent_mathematical_review_complete'] is True
    assert acceptance['independent_evidence_review_complete'] is True
    frozen = {f: sha((root / f).read_bytes()) for f in FROZEN}
    milestone_path = root / 'blueprint/milestones.json'
    catalogue_path = root / 'blueprint/atomic/catalogue.json'
    audit_path = root / 'blueprint/evidence/complete-source-audit.json'
    milestones, catalogue, receipt = map(read, [milestone_path, catalogue_path, audit_path])
    old_milestones, old_catalogue = copy.deepcopy(milestones), copy.deepcopy(catalogue)
    old_receipt = copy.deepcopy(receipt)
    nodes = {n['id']: n for n in milestones['nodes']}
    target = nodes[ACTION]
    assert target['status'] == 'open'
    assert target['needs'] == NEEDS
    assert any(nodes[n]['status'] != 'proved' for n in NEEDS)
    source_hashes = {p: h for p, h in verification['source']['source_and_controls_sha256'].items()
                     if p.startswith(PREFIX) and p.endswith('.lean')}
    assert len(source_hashes) == 7
    for path, expected in source_hashes.items():
        assert sha((root / path).read_bytes()) == expected, path
    conditions = [
        {'node': NEEDS[0], 'hypothesis':
         'One fixed original coherent correction family C, its common neck threshold N and '
         'the same regional states x_{b,R} for every allowed breaking b and every R >= N. '
         'The original closed correction ball lies in the same tube region; the retained '
         'frames, positive weight, preglues, phase and literal restored maps are those of C.'},
        {'node': NEEDS[1], 'hypothesis':
         'For every original member of that same C and every R >= N, its literal restored '
         'map is smooth on the closed strip. The original state, datum, weight, frame, '
         'phase, boundary tracks and full chord paths are retained.'},
        {'node': NEEDS[2], 'hypothesis':
         'For every original member of that same C and every R >= N, its literal restored '
         'map satisfies the original pointwise continuation equation of K on the open '
         'strip, retaining K, its Hamiltonian and structure and that same map.'},
    ]
    evidence = (
        'Conditional on the unchanged original coherent-correction, smooth-recovery and '
        'physical-equation inputs. The general paperFiniteEnergy theorem applies to every '
        'supplied retained frame family, all nine original paper continuation constructors, '
        'both breaking signs and both moving directions, at the same positive weight and '
        'every originally admitted neck and state in the full original tube region. '
        'Original component end rates and exact exterior translations give the literal '
        'preglue longitudinal L2 estimate; the retained weighted coordinate and fixed '
        'readout transfer it to the same physical map; its original pointwise equation '
        'gives IntegrableOn (continuationDensity K g) openStrip. Apply this general theorem '
        'to C\'s own frames and selected states; no correction or geometric witness is '
        'reselected and no desired-map energy premise is assumed. Seven fresh roots, '
        '24 complete public types, three complete contract bodies and all 129 declarations '
        'from six actual implementation origins (including 64 private declarations) passed '
        'the recursive standard-three axiom audit and independent original-contract/evidence '
        'review. Verification: ' + OUT + 'verification.json; original-contract acceptance: '
        + OUT + 'contract-acceptance.json.'
    )
    for document in [milestones, catalogue]:
        found = [n for n in document['nodes'] if n['id'] == ACTION]
        assert len(found) == 1
        node = found[0]
        for field in IMMUTABLE:
            assert node.get(field) == target.get(field), field
        node['status'] = 'conditional'
        node['files'] = list(dict.fromkeys(node['files'] + sorted(source_hashes)))
        node['evidence'] = evidence
        node['conditionalOn'] = copy.deepcopy(conditions)
    parsed = read(args.parsed_audit)
    audit = parsed['JainFirst.Unconditional.ContinuationFiniteEnergy.Audit']
    records = audit['PUBLIC']
    assert len(records) == 24
    descriptions = {
        'PreglueLp': 'Literal original negative/positive preglues, exact exterior agreement with '
                    'their component maps and original translations; component longitudinal L2 '
                    'premises are discharged by PreglueComponents. The compact middle is smooth.',
        'PreglueComponents': 'Original component end-rate suppliers, actual full outer chord '
                            'identification, complete limit levels and original native components; '
                            'these derive all component and preglue longitudinal L2 inputs.',
        'FramedEnergy': 'The same original framed tube/readout, positive weight and regional state; '
                        'closed-strip physical smoothness, the literal centre longitudinal L2 '
                        'estimate and, for energy, the original pointwise equation and exact ends. '
                        'Coordinate smoothness and ambient normalization are derived; paper '
                        'consumers discharge the centre L2 premise internally.',
        'Compact': 'The supplied original compact retained frames, both breaking signs, every '
                   'originally admitted neck and full-region state, original rates, levels and '
                   'exact collars; closed-strip smoothness and original pointwise equation of '
                   'that same literal physical map. No target finite-energy premise.',
        'Moving': 'The supplied original moving retained frames and full moving target, both '
                  'breaking signs and either original direction, every admitted neck and full-region '
                  'state, original rates, levels and collars; smoothness and original equation of '
                  'the same literal map. No target-compactness or target-energy premise.',
        'Paper': 'The original positive packet weight and every supplied retained family T, all '
                 'nine original paper constructors, every original member, both breaking signs '
                 'and directions. The original rates, levels and collars are supplied internally. '
                 'Use general paperFiniteEnergy at C\'s exact T for the action; the named default '
                 'retainedPaperFiniteEnergy is a separate corollary.',
    }
    contract = receipt['activeContracts'][ACTION]
    for row in records:
        module = row['module'].rsplit('.', 1)[1]
        path = PREFIX + module + '.lean'
        short = row['name'].rsplit('.', 1)[1]
        text = (root / path).read_text()
        match = re.search(r'^(?:theorem|def) ' + re.escape(short) + r'\b', text, re.M)
        assert match, row['name']
        material = descriptions[module]
        if short == 'framedSection_finiteEnergy':
            material = ('The same original framed tube/readout, positive weight, regional '
                        'state, literal centre longitudinal L2, closed-strip physical '
                        'smoothness, original pointwise equation and exact autonomous '
                        'collars. This generic theorem explicitly takes an open '
                        'neighborhood, a smooth normalizer of the same ambient embedding, '
                        'its image condition and LeftInverse property. The subsequent '
                        'framedSection_finiteEnergy_of_exactEnds wrapper derives this '
                        'normalizer from that same smooth embedding.')
        elif short == 'framedSection_physicalLongitudinal_memLp_two':
            material = ('The same original framed tube/readout, positive weight and '
                        'full-region state, closed-strip smoothness of its literal '
                        'physical map and longitudinal L2 of the literal centre. '
                        'Coordinate smoothness is derived through the retained readout; '
                        'the conclusion is physical longitudinal L2 for that same map.')
        contract['sourceChecks'].append({
            'path': path, 'declaration': row['name'], 'line': text[:match.start()].count('\n') + 1,
            'materialHypotheses': material,
            'role': 'statement' if row['kind'] == 'definition' else 'proof',
            'sourceSha256': source_hashes[path],
        })
    audit_source = root / (PREFIX + 'Audit.lean')
    audit_text = audit_source.read_text()
    contract['sourceChecks'].append({
        'path': PREFIX + 'Audit.lean', 'declaration': 'run_cmd',
        'line': audit_text[:audit_text.index('run_cmd do')].count('\n') + 1,
        'materialHypotheses': 'Exhaustive actual-origin audit, including private and generated '
            'declarations; 24 complete required public types and three complete contract bodies; '
            '129 actual-origin declarations, 64 private and 65 exported. Recursive axioms are '
            'confined to propext, Classical.choice and Quot.sound. Independent type semantics '
            'and provider-bound execution acceptance are recorded separately.',
        'role': 'audit', 'sourceSha256': source_hashes[PREFIX + 'Audit.lean'],
    })
    contract['reviewBasis'].append('continuationFiniteEnergy4210')
    contract['nodeSha256'] = digest(target)
    for path, expected in source_hashes.items():
        assert path not in receipt['sourceSha256'] or receipt['sourceSha256'][path] == expected
        receipt['sourceSha256'][path] = expected
    receipt['statusCounts'] = dict(collections.Counter(n['status'] for n in milestones['nodes']))
    receipt['continuationFiniteEnergy4210'] = {
        'actions': [ACTION], 'statusChanges': {ACTION: 'open -> conditional'},
        'proofSourceCommit': verification['source']['producer_head'],
        'checkedSourceCommit': verification['source']['actual_source_commit'],
        'checkedSourceTree': verification['source']['actual_source_tree'],
        'producerRun': verification['producer_run_id'],
        'producerAttempt': verification['producer_attempt'],
        'producerArtifact': verification['producer_artifact_id'],
        'providerZipSha256': verification['provider_zip_digest'].removeprefix('sha256:'),
        'verification': OUT + 'verification.json',
        'verificationSha256': sha(args.verification.read_bytes()),
        'mathematicalAcceptance': OUT + 'contract-acceptance.json',
        'mathematicalAcceptanceSha256': sha(args.acceptance.read_bytes()),
        'conditionalOn': conditions, 'sourceSha256': source_hashes,
        'scope': 'Only the finite-energy action status/evidence is updated. Its original statement, '
                 'assumptions, ordered needs, title, group and paper assignment are preserved. '
                 'All other node records, arrows, frozen layout and header remain unchanged. '
                 'The original provider ZIP and complete verifier/provider inputs and receipts '
                 'are preserved in the linked durable evidence archive. Compatible imported '
                 'cache bodies are trusted through ordinary Lake provenance; no independent '
                 'recompilation of all inherited dependencies is claimed.',
        'addedActions': [], 'retiredActions': [], 'arrowsAdded': 0, 'arrowsRemoved': 0,
    }
    for before, after in [(old_milestones, milestones), (old_catalogue, catalogue)]:
        assert [n for n in before['nodes'] if n['id'] != ACTION] == [n for n in after['nodes'] if n['id'] != ACTION]
        original = next(n for n in before['nodes'] if n['id'] == ACTION)
        changed = next(n for n in after['nodes'] if n['id'] == ACTION)
        assert all(original.get(k) == changed.get(k) for k in IMMUTABLE)
    assert {k: v for k, v in old_receipt['activeContracts'].items() if k != ACTION} == {
        k: v for k, v in receipt['activeContracts'].items() if k != ACTION}
    assert all(receipt['sourceSha256'].get(k) == v
               for k, v in old_receipt['sourceSha256'].items() if k not in source_hashes)
    mutable_receipt_keys = {'activeContracts', 'sourceSha256', 'statusCounts',
                            'continuationFiniteEnergy4210'}
    assert {k: v for k, v in old_receipt.items() if k not in mutable_receipt_keys} == {
        k: v for k, v in receipt.items() if k not in mutable_receipt_keys}
    for path, data in [(milestone_path, milestones), (catalogue_path, catalogue), (audit_path, receipt)]:
        write(path, data)
    (root / OUT).mkdir(parents=True, exist_ok=True)
    (root / OUT / 'verification.json').write_bytes(args.verification.read_bytes())
    (root / OUT / 'contract-acceptance.json').write_bytes(args.acceptance.read_bytes())
    assert frozen == {f: sha((root / f).read_bytes()) for f in FROZEN}
    write(root / OUT / 'metadata-scope-check.json', {
        'action': ACTION, 'all_other_nodes_unchanged': True,
        'original_contract_and_ordered_needs_unchanged': True,
        'frozen_files_sha256': frozen, 'node_count': len(milestones['nodes']),
        'edge_count': sum(len(n['needs']) for n in milestones['nodes']),
        'status_counts': receipt['statusCounts'],
        'basis': 'Before and after comparison in this exact metadata integration worktree; '
                 'the ordinary blueprint builder is still required separately.',
    })
    print(json.dumps({'updated': ACTION, 'status': 'conditional',
                      'status_counts': receipt['statusCounts'], 'frozen_unchanged': True}))


if __name__ == '__main__':
    main()
