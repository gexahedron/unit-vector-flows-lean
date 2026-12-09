#!/usr/bin/env python3
"""Apply exactly the independently accepted original base-breaking action."""
import collections
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
B = ROOT / 'blueprint/evidence/base-index-two-breaking-recovery-20261209'
ACTION = 'ordinary-low-dimensional-compactification--base-index-two-breaking'
KEY = 'baseIndexTwoBreakingRecovered20261209'
SOURCE = '302100deefd4ac931e732174e2081ee67ed6f142'

def read(p):
    return json.loads(p.read_text())

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def write(p, data):
    p.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')

def digest(node):
    return hashlib.sha256(json.dumps({k:v for k,v in node.items() if k not in
        {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}},
        ensure_ascii=False, sort_keys=True).encode()).hexdigest()

proposal = read(B / 'publication-proposal/proposal.json')
before = read(B / 'publication-before.json')
compat = read(B / 'publication-compatibility.json')
assert compat['decision'] == 'PASS' and compat['source_commit'] == SOURCE
assert compat['project_source_count'] == 3578
assert compat['original_contract_unchanged'] and compat['all_original_inputs_formalized']
for path, expected in before['protected_sha256'].items():
    assert sha(ROOT / path) == expected, path
for path, expected in proposal['source_sha256'].items():
    assert sha(ROOT / path) == expected, path
for path, record in compat['project_sources'].items():
    assert sha(ROOT / path) == record['sha256'], path
for path, record in compat['configuration'].items():
    expected = record['sha256'] if isinstance(record,dict) else record
    assert sha(ROOT / path) == expected, path
stage = B / 'accepted/run-48389201775-attempt1'
expected_reports = {
    'independent-artifact-acceptance.json': 'f68593453d02a3a03f621cfa12c344dd059babbeba51be3437b274a712a0617a',
    'independent-original-contract-review.json': '766a1e75b6bf3726e9e2f2e6a9d584106d4b43ad3da6cf27632e15d5818325f9',
    'independent-axiom-audit-review.json': 'a0cde2f0d0c0133ef581538e2eb843e04b6e0d93de9f5e83470e832002a6dbc0',
}
reports = []
for name, expected in expected_reports.items():
    p = stage / name
    assert sha(p) == expected, name
    report = read(p)
    assert report['decision'] == 'PASS' and report['action'] == ACTION
    assert report['source_commit'] == SOURCE
    assert report['source_sha256'] == proposal['source_sha256']
    reports.append({'path': str(p.relative_to(ROOT)), 'sha256': expected,
                    'decision': 'PASS', 'reviewer': report['reviewer']})

milestones = read(ROOT / 'blueprint/milestones.json')
assert milestones['meta'] == before['meta'] and milestones['nodes'] == before['nodes']
node = next(n for n in milestones['nodes'] if n['id'] == ACTION)
assert digest(node) == proposal['original_action_sha256']
old = copy.deepcopy(node)
node['status'] = 'proved'
node['files'] += [p for p in proposal['source_files_to_append'] if p not in node['files']]
node['evidence'] = proposal['evidence_text_draft_apply_only_after_ACCEPTED']
assert digest(node) == proposal['planned_node_digest_if_text_unchanged']
for field in proposal['preserved_target_fields']:
    assert node[field] == old[field], field
counts = dict(collections.Counter(n['status'] for n in milestones['nodes']))
assert counts == {'proved':609,'open':171,'conditional':11}, counts
assert sum(len(n['needs']) for n in milestones['nodes']) == 2340
acceptance = {
    'schema':'base-index-two-breaking-final-acceptance/v1', 'decision':'ACCEPTED',
    'action':ACTION, 'source_commit':SOURCE,
    'original_mathematical_source_commit':'de5089ee81553babc17553653851f0e280eb4d7b',
    'executed_workflow_commit':'3ba41da38d9ba3479885c9b3f994891c4361ba78',
    'producer':{'repository':'gexahedron/unit-vector-flows-lean','run_id':48389201775,
                'attempt':1,'job_id':148608002118,'conclusion':'success',
                'url':'https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48389201775'},
    'artifact':read(stage/'independent-artifact-acceptance.json')['artifact'],
    'reports':reports,
    'publication_compatibility':{'path':str((B/'publication-compatibility.json').relative_to(ROOT)),
        'sha256':sha(B/'publication-compatibility.json'),'project_sources':3578,'configurations':3,
        'publication_base_commit':before['publication_base_commit'],'decision':'PASS'},
    'source_sha256':proposal['source_sha256'],
    'original_node_sha256':digest(old), 'accepted_node_sha256':digest(node),
    'fresh_strict_roots':8, 'implementation_origins':6, 'declarations':71,
    'private_declarations':42, 'required_public_heads':13,
    'recursive_axioms':['propext','Classical.choice','Quot.sound'],
    'original_statement_assumptions_needs_and_selected_witnesses_preserved':True,
    'manuscript_change_required':False,
    'scope':'The original concentration-free base-stage required-index-two breaking action on the same retained packet, weight, base product choices, selected profiles, subsequence and centres. Complete same-centre jets, energy and integral class, one index-two or two index-one levels and native quotient isolation. No compactification, bubbled-face or collar acceptance.',
    'historical_review_limit':'The three lost original independent reviewer bodies were not recovered. New independent actual-run artifact, original-contract and exhaustive axiom reviews provide this acceptance; historical and native diagnostic reports remain unchanged.',
    'status_counts_before':dict(collections.Counter(n['status'] for n in before['nodes'])),
    'status_counts_after':counts,'active_nodes':791,'dependency_arrows':2340,
}
write(B/'final-acceptance.json',acceptance)
write(ROOT/'blueprint/milestones.json',milestones)
catalogue_path = ROOT/'blueprint/atomic/catalogue.json'
catalogue = read(catalogue_path)
cat_node = next(n for n in catalogue['nodes'] if n['id'] == ACTION)
assert cat_node == old
cat_node.clear();cat_node.update(node)
write(catalogue_path,catalogue)
audit_path = ROOT/'blueprint/evidence/complete-source-audit.json'
audit=read(audit_path)
contract=audit['activeContracts'][ACTION]
assert contract['nodeSha256'] == digest(old)
contract['nodeSha256']=digest(node)
contract['reviewBasis'].append(KEY)
contract['sourceChecks'] += proposal['source_checks_to_append']
for path,expected in proposal['source_sha256'].items():
    assert path not in audit['sourceSha256'] or audit['sourceSha256'][path] == expected
    audit['sourceSha256'][path]=expected
audit['statusCounts']=counts
record={'actions':[ACTION],'sourceCommit':SOURCE,
    'acceptance':'evidence/base-index-two-breaking-recovery-20261209/final-acceptance.json',
    'acceptanceSha256':sha(B/'final-acceptance.json'),'reports':reports,
    'freshRoots':8,'origins':6,'declarations':71,'privateDeclarations':42,
    'requiredPublicHeads':13,'recursiveAxioms':acceptance['recursive_axioms'],
    'originalStatementAssumptionsAndNeedsPreserved':True,'manuscriptChangeRequired':False}
assert KEY not in audit
audit[KEY]=record
write(audit_path,audit)
manifest_path=ROOT/'blueprint/atomic/manifest.json'
manifest=read(manifest_path)
assert KEY not in manifest
manifest[KEY]={**record,'statusChanges':{ACTION:'open -> proved'},'addedActions':[],
    'retiredActions':[],'arrowsAdded':0,'arrowsRemoved':0,
    'statusCountsBefore':acceptance['status_counts_before'],'statusCountsAfter':counts,
    'activeActions':791,'dependencyArrows':2340,'previousRecords':'evidence/base-index-two-breaking-recovery-20261209/original-action.json',
    'sourceSha256':proposal['source_sha256'],'scope':acceptance['scope']}
write(manifest_path,manifest)
readme_path=ROOT/'blueprint/README.md'
text=readme_path.read_text()
old_counts='The current graph contains 791 actions and 2337 arrows: 605 Formalized, 180 Open and 6 Conditional.'
new_counts='The current graph contains 791 actions and 2340 arrows: 609 Formalized, 171 Open and 11 Conditional.'
assert text.count(old_counts)==1
text=text.replace(old_counts,new_counts)
marker='<!-- BEGIN base-index-two-breaking-recovery-20261209 accepted publication -->'
assert marker not in text
paragraph=marker+'\n'+proposal['readme_paragraph_draft']+'\n<!-- END base-index-two-breaking-recovery-20261209 accepted publication -->\n\n'
pos=text.index('<!-- BEGIN disc-slice-coordinates56 accepted publication -->')
text=text[:pos]+paragraph+text[pos:]
readme_path.write_text(text)
coord_path=ROOT/'blueprint/coordination.md'
text=coord_path.read_text()
assert marker not in text
text+='\n'+marker+'\n\nThe original base-stage index-two breaking action is now accepted and Formalized. Recovery preserves all seven original Lean sources from `de5089ee81553babc17553653851f0e280eb4d7b`; `CompleteAudit.lean` supplies the complete current audit. Successful Linux run 48389201775, attempt 1, freshly checked eight roots at source `302100deefd4ac931e732174e2081ee67ed6f142`. The same selected profiles, subsequence, centres, packet, positive weight and base products are retained, with exact jets, energy/class conservation and native index-one isolation. [Final acceptance](evidence/base-index-two-breaking-recovery-20261209/final-acceptance.json) binds the independent actual artifact, original-contract and exhaustive 71-declaration Std3 reviews and all 3578 current transitive project sources. The historical PR101 claim is preserved and its mathematical recovery is completed here; the three lost original independent reviewer bodies were not recovered. Compactification topology, bubbles and collars retain their separate obligations.\n\n<!-- END base-index-two-breaking-recovery-20261209 accepted publication -->\n'
coord_path.write_text(text)
print(json.dumps({'decision':'APPLIED','action':ACTION,'node_sha256':digest(node),'status_counts':counts},indent=2))
