#!/usr/bin/env python3
"""Independent read-only review of the recovered reduction integration."""
from __future__ import annotations

import collections
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path('/tmp/jain-simplify-7257/repo')
BASE = Path('/tmp/jain-simplify-7257/baseline')
OUT = Path('/tmp/jain-simplify-7257/recovered-reviews')
BASE_COMMIT = '0de5c122393fa1a0a7ad9e4b5f973a2b122d461c'
PACKET = 'blueprint/evidence/further-proof-reduction-7257/'
GENERATED = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
RETIRED = {
    'continuation-maps--boundary-gluing', 'strip-gluing',
    'collar-coverage--disc-slice-closeness',
    'continuation-maps--breaking-slice-closeness',
    'continuation-homotopies--composition-coherent-corrections',
    'continuation-homotopies--end-breaking-coherent-corrections',
    'continuation-homotopies--end-breaking-total-energy',
    'continuation-homotopies--end-breaking-collar',
    'continuation-homotopies--composition-collar',
    'continuation-homotopies--identity-collar',
    'continuation-homotopies--parameter-boundary-topology',
}
CORRECTED = {
    'continuation-homotopies--composition-equation-continuity',
    'continuation-homotopies--end-breaking-equation-continuity',
    'continuation-homotopies--end-breaking-source-identifications',
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def data(path):
    return json.loads(path.read_text())


def action_digest(node):
    return sha(json.dumps({k: v for k, v in node.items() if k not in GENERATED},
                          ensure_ascii=False, sort_keys=True).encode())


def git_bytes(path):
    return subprocess.check_output(['git', 'show', BASE_COMMIT + ':' + path], cwd=ROOT)


def counts(nodes):
    return {'nodes': len(nodes), **dict(sorted(collections.Counter(n['status'] for n in nodes.values()).items()))}


failures = []
checks = {}


def check(name, condition, detail=None):
    checks[name] = bool(condition)
    if not condition:
        failures.append({'check': name, 'detail': detail})


inputs = [
    'blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
    'blueprint/evidence/complete-source-audit.json',
    PACKET + 'reduction-spec.json', PACKET + 'reduction-patches.json',
    PACKET + 'migration.json', PACKET + 'continuity-contract-corrections.json',
    PACKET + 'external-newton-review.md',
    'blueprint/atomic/history/further-proof-reduction-7257-before.json',
    'blueprint/build.py', 'blueprint/template.html', 'blueprint/organized_layout.py',
    'lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
]
snapshot = {p: sha((ROOT / p).read_bytes()) for p in inputs}
baseline_bound = {}
for p in inputs[:3]:
    raw = (BASE / p).read_bytes()
    baseline_bound[p] = sha(raw)
    check('exact_upstream_baseline:' + p, raw == git_bytes(p))

bm = data(BASE / inputs[0]); cm = data(ROOT / inputs[0])
bc = data(BASE / inputs[1]); cc = data(ROOT / inputs[1])
ba = data(BASE / inputs[2]); ca = data(ROOT / inputs[2])
bn = {n['id']: n for n in bm['nodes']}; cn = {n['id']: n for n in cm['nodes']}
bcat = {n['id']: n for n in bc['nodes']}; ccat = {n['id']: n for n in cc['nodes']}
spec = data(ROOT / (PACKET + 'reduction-spec.json'))
migration = data(ROOT / (PACKET + 'migration.json'))
correction = data(ROOT / (PACKET + 'continuity-contract-corrections.json'))
history = data(ROOT / 'blueprint/atomic/history/further-proof-reduction-7257-before.json')
hn = {n['id']: n for n in history['nodes']}

check('baseline_count', counts(bn) == {'nodes': 733, 'proved': 613, 'open': 108, 'conditional': 12}, counts(bn))
check('current_count', counts(cn) == {'nodes': 722, 'proved': 613, 'open': 97, 'conditional': 12}, counts(cn))
check('unique_active_ids', len(cn) == len(cm['nodes']))
check('exact_retirements', bn.keys() - cn.keys() == RETIRED, sorted(bn.keys() - cn.keys()))
check('no_new_active_actions', not (cn.keys() - bn.keys()), sorted(cn.keys() - bn.keys()))
check('all_retired_actions_were_open', all(bn[n]['status'] == 'open' for n in RETIRED))
check('spec_retirements_match', set(spec['retireOpen']) == RETIRED)
check('migration_retirements_match', set(migration['retired']) == RETIRED)
check('zero_promotions', migration['promoted'] == [] and spec['promoteOpen'] == [] and spec['promoteConditional'] == [])
check('zero_added_open', spec['addedOpen'] == [] and correction['newOpenActions'] == 0)
check('surviving_statuses_unchanged', all(cn[n]['status'] == bn[n]['status'] for n in cn))
check('surviving_assumptions_unchanged', all(cn[n].get('assumptions') == bn[n].get('assumptions') for n in cn))
check('surviving_witnesses_unchanged', all(cn[n].get('witnesses') == bn[n].get('witnesses') for n in cn))

conditional = sorted(n for n in bn if bn[n]['status'] == 'conditional')
check('all_12_conditional_full_records_unchanged', len(conditional) == 12 and all(cn.get(n) == bn[n] for n in conditional))
peer = ['continuation-maps--breaking-preglue-closeness', 'cylindrical-continuation-energy']
check('peer_promotions_preserved_exactly', all(cn[n] == bn[n] for n in peer))
check('peer_preglue_remains_conditional', cn[peer[0]]['status'] == 'conditional')
check('peer_energy_remains_proved', cn[peer[1]]['status'] == 'proved')

diffs = {}
for n in cn:
    d = sorted(k for k in bn[n].keys() | cn[n].keys()
               if k not in GENERATED and bn[n].get(k) != cn[n].get(k))
    if d:
        diffs[n] = d
needs_changed = {n for n, d in diffs.items() if 'needs' in d}
nonedge_changes = {n: [k for k in d if k != 'needs'] for n, d in diffs.items() if any(k != 'needs' for k in d)}
check('exact_three_surviving_text_corrections', set(nonedge_changes) == CORRECTED, nonedge_changes)
check('only_statement_and_evidence_corrected', all(set(d) == {'statement', 'evidence'} for d in nonedge_changes.values()), nonedge_changes)
check('exact_23_dependency_rewrites', len(needs_changed) == 23, len(needs_changed))
check('corrected_producer_needs_unchanged', all(cn[n]['needs'] == bn[n]['needs'] for n in CORRECTED))
check('corrected_producer_files_unchanged', all(cn[n]['files'] == bn[n]['files'] for n in CORRECTED))

correction_ids = [x['id'] for x in correction['changes']]
check('exact_three_correction_snapshots', len(correction_ids) == 3 and set(correction_ids) == CORRECTED)
correction_bindings = {}
for x in correction['changes']:
    n = x['id']
    binding = {
        'beforeNodeMatchesUpstream': x['before'] == bn[n],
        'afterNodeMatchesCurrent': x['after'] == cn[n],
        'beforeSourceAuditMatchesUpstream': x['beforeSourceAuditContract'] == ba['activeContracts'][n],
        'afterSourceAuditMatchesCurrent': x['afterSourceAuditContract'] == ca['activeContracts'][n],
        'beforeActionSha256Valid': x['beforeSourceAuditContract']['nodeSha256'] == action_digest(x['before']),
        'afterActionSha256Valid': x['afterSourceAuditContract']['nodeSha256'] == action_digest(x['after']),
    }
    correction_bindings[n] = binding
    check('exact_correction_binding:' + n, all(binding.values()), binding)
check('correction_baseline', correction['baseline'] == BASE_COMMIT)

check('source_inventory_unchanged', ca['sourceSha256'] == ba['sourceSha256'])
check('source_inventory_count', len(ca['sourceSha256']) == 3248)
source_errors = []
for name, expected in ca['sourceSha256'].items():
    p = ROOT / name
    if not p.is_file():
        source_errors.append({'path': name, 'reason': 'missing'})
    elif not p.resolve().is_relative_to(ROOT.resolve()):
        source_errors.append({'path': name, 'reason': 'outside root'})
    elif sha(p.read_bytes()) != expected:
        source_errors.append({'path': name, 'reason': 'sha256 mismatch'})
check('all_3248_source_bytes_match', not source_errors, source_errors)

check('source_audit_exact_active_ids', set(ca['activeContracts']) == set(cn))
digest_errors = [n for n in cn if ca['activeContracts'][n]['nodeSha256'] != action_digest(cn[n])]
check('all_722_action_digests_valid', not digest_errors, digest_errors)
required_sources = set()
for n, node in cn.items():
    review = ca['activeContracts'][n]
    check('review_basis_present:' + n, bool(review['reviewBasis'] and review['sourceChecks']))
    required_sources.update(node['files'])
    required_sources.update(x['path'] for x in review['sourceChecks'])
check('all_active_source_paths_fingerprinted', required_sources <= ca['sourceSha256'].keys(), sorted(required_sources - ca['sourceSha256'].keys()))
check('surviving_actual_source_checks_unchanged', all(ca['activeContracts'][n]['sourceChecks'] == ba['activeContracts'][n]['sourceChecks'] for n in cn))
check('unaffected_audit_records_unchanged', all(ca['activeContracts'][n] == ba['activeContracts'][n] for n in cn if n not in needs_changed | CORRECTED))
check('audit_counts_match', ca['activeNodeCount'] == len(cn) and ca['statusCounts'] == {k:v for k,v in counts(cn).items() if k != 'nodes'})
check('audit_edge_count_match', ca['activeEdgeCount'] == sum(len(n['needs']) for n in cn.values()))

check('active_catalogue_exact', all(ccat.get(n) == node for n, node in cn.items()))
check('retired_catalogue_records_preserved', all(ccat[n] == bn[n] for n in RETIRED))
check('history_exact_34_records', set(hn) == RETIRED | needs_changed and len(hn) == 34)
check('history_nodes_match_upstream', all(hn[n] == bn[n] for n in hn))
check('history_source_audits_match_upstream', all(history['sourceAuditContracts'][n] == ba['activeContracts'][n] for n in hn))

dangling = {n: sorted(set(node['needs']) - cn.keys()) for n, node in cn.items() if not set(node['needs']) <= cn.keys()}
check('no_dangling_prerequisites', not dangling, dangling)


def ancestors(nodes):
    cache = {}; active = set()
    def visit(n):
        if n in cache:
            return cache[n]
        if n in active:
            raise RuntimeError('cycle at ' + n)
        active.add(n)
        result = set(nodes[n]['needs'])
        for parent in nodes[n]['needs']:
            result.update(visit(parent))
        active.remove(n)
        cache[n] = result
        return result
    for n in nodes:
        visit(n)
    return cache


try:
    old_anc = ancestors(bn); new_anc = ancestors(cn)
    check('graphs_acyclic', True)
    ancestor_errors = [n for n in cn if new_anc[n] != old_anc[n] & cn.keys()]
    check('all_surviving_ancestor_sets_preserved', not ancestor_errors, ancestor_errors)
except Exception as error:
    check('graphs_acyclic', False, str(error))

for p, expected in migration['reviewSha256'].items():
    check('pinned_migration_review:' + p, (ROOT / p).is_file() and sha((ROOT / p).read_bytes()) == expected)
check('spec_hash_pinned', migration['specSha256'] == snapshot[PACKET + 'reduction-spec.json'])
check('patch_hash_pinned', migration['patchSha256'] == snapshot[PACKET + 'reduction-patches.json'])
for p, expected in migration['validatorsUnchanged'].items():
    check('validator_byte_preservation:' + p, sha((ROOT / p).read_bytes()) == expected == sha(git_bytes(p)))
for p in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
    check('build_pin_preservation:' + p, (ROOT / p).read_bytes() == git_bytes(p))

changed_git = subprocess.check_output(['git','diff','--name-only',BASE_COMMIT,'--'],cwd=ROOT,text=True).splitlines()
lean_changes = [p for p in changed_git if p.endswith('.lean')]
check('no_git_lean_changes', not lean_changes, lean_changes)
check('migration_stage_clearly_labeled', 'before' in migration.get('evidenceStage','').lower() and 'stage only' in migration.get('scopeNote','').lower())

paper = 'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex'
paper_hash = sha((ROOT/paper).read_bytes())
final_snapshot = {p: sha((ROOT/p).read_bytes()) for p in inputs}
check('reviewed_inputs_stable_during_check', snapshot == final_snapshot)
report = {
    'schema': 1,
    'reviewer': 'external_reuse',
    'reviewKind': 'Fresh post-recovery independent source/contract integration check',
    'baselineCommit': BASE_COMMIT,
    'checkoutHeadAtReview': subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
    'verdict': 'accept' if not failures else 'reject',
    'beforeCounts': counts(bn), 'afterCounts': counts(cn),
    'netOpenRetirementsCreditedToThisChange': len(RETIRED),
    'retiredIds': sorted(RETIRED), 'correctionIds': sorted(CORRECTED),
    'conditionalIdsPreserved': conditional,
    'dependencyRewriteIds': sorted(needs_changed),
    'survivingTextChanges': nonedge_changes,
    'sourceFingerprintCount': len(ca['sourceSha256']),
    'sourceFingerprintDictionarySha256': sha(json.dumps(ca['sourceSha256'],sort_keys=True).encode()),
    'currentSourceByteErrors': source_errors,
    'activeActionDigestErrors': digest_errors,
    'correctionBindings': correction_bindings,
    'baselineFileSha256': baseline_bound,
    'reviewedFileSha256': snapshot,
    'manuscriptTexSha256AtReview': paper_hash,
    'checks': checks,
    'failures': failures,
    'limits': [
        'No Lean compiler or fresh theorem acceptance gate was run by this review.',
        'This receipt does not certify PDF rendering, HTML rendering, or paper-reference reindexing.',
        'The separately labeled migration receipt describes its pre-correction stage; current file hashes are recorded here.',
        'Mathematical acceptance of the four Newton/slice deductions is in external-newton-review.md; the other seven deductions have separate reviews.',
    ],
}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'post-recovery-contract-review.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['verdict','beforeCounts','afterCounts','sourceFingerprintCount','activeActionDigestErrors','failures']},ensure_ascii=False,indent=2))
