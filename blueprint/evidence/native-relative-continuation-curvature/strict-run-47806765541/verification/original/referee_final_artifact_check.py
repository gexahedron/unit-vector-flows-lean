#!/usr/bin/env python3
"""Independent exact-source, actual-origin and consumer acceptance checks."""
import hashlib
import json
from pathlib import Path
import re

base = Path('/tmp/jain-c1c23a72-build/strict-evidence-47806765541')
repo = Path('/tmp/jain-c1c23a72-repo')
review_path = Path('/tmp/jain-c1c23a72-math-reviewed-sources.json')
review = json.loads(review_path.read_text())
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
probe_hash = '2996f0d758dd70fb3839c0e7812a58e4fa69c4aa1fb59b0d78e59e0d840a1a94'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


manifest = json.loads((base / 'manifest.json').read_text())
assert manifest['source_commit'] == '54ce3384e31724ea978b53ad27bb91598b5cc5a6'
assert manifest['run_id'] == '47806765541'
assert manifest['candidate_complete'] is True

source_checks = {}
receipt_checks = {}
for path, expected in review['source_sha256'].items():
    archived = base / 'proof-source' / path
    assert sha(archived) == expected == sha(repo / path), path
    source_checks[path] = expected
    module = path.removesuffix('.lean').replace('/', '.')
    receipt = json.loads((base / 'receipts' / (module + '.json')).read_text())
    assert receipt['module'] == module
    assert receipt['exit_code'] == 0
    assert receipt['stable'] is True
    assert receipt['warningAsError'] is True
    assert '-DwarningAsError=true' in receipt['command']
    assert receipt['source_and_imports_before'] == receipt['source_and_imports_after']
    source_key = str(Path(receipt['cwd']) / path)
    assert receipt['source_and_imports_before'][source_key] == expected
    log = base / 'logs' / (module + '.log')
    assert sha(log) == receipt['log_sha256']
    assert receipt['all_six_artifacts'] is True
    assert len(receipt['artifacts']) == 6
    for artifact, digest in receipt['artifacts'].items():
        relative = artifact.split('/lib/lean/', 1)[1]
        assert sha(base / 'fresh-artifacts' / relative) == digest, artifact
    receipt_checks[module] = {
        'exit_code': 0, 'warningAsError': True, 'inputs_unchanged': True,
        'output_parts_checked': 6, 'seconds': receipt['seconds'],
        'receipt_sha256': sha(base / 'receipts' / (module + '.json')),
        'log_sha256': receipt['log_sha256'],
    }

audit_name = 'JainFirst.Pairwise.NativeRelativeContinuationCurvatureAudit'
audit_source = base / 'proof-source' / (audit_name.replace('.', '/') + '.lean')
audit_text = audit_source.read_text()
expected_heads = re.findall(r'\(`([^\s,]+), "theorem"\)', audit_text)
expected_origins = re.findall(r'^public import ([^\s]+)$', audit_text, re.M)
assert len(expected_heads) == len(set(expected_heads)) == 33
assert len(expected_origins) == len(set(expected_origins)) == 6
audit_log = (base / 'logs' / (audit_name + '.log')).read_text()


def audit_json(marker):
    return [json.loads(s) for s in re.findall(marker + r' (\{[^\n]*\})', audit_log)]


rows = audit_json('NATIVE_RELATIVE_CORRECTION_AXIOMS')
origins = audit_json('NATIVE_RELATIVE_CORRECTION_ORIGIN')
summaries = audit_json('NATIVE_RELATIVE_CORRECTION_SUMMARY')
assert len(summaries) == 1
summary = summaries[0]
assert len(rows) == len({row['name'] for row in rows}) == summary['declarations'] == 79
assert len(origins) == summary['origins'] == 6
assert {row['module'] for row in rows} == set(expected_origins)
assert {row['module'] for row in origins} == set(expected_origins)
assert {row['name'] for row in rows if row['required_public']} == set(expected_heads)
assert sum(row['required_public'] for row in rows) == summary['required_public'] == 33
assert sum(row['private'] for row in rows) == summary['private'] == 41
assert all(not row['private'] for row in rows if row['required_public'])
for row in rows:
    assert set(row['axioms']) <= allowed, row['name']
for origin in origins:
    group = [row for row in rows if row['module'] == origin['module']]
    assert len(group) == origin['declarations']
    assert sum(row['private'] for row in group) == origin['private']
    assert sum(row['required_public'] for row in group) == origin['required_public']
assert set(summary['distinct_axioms']) == set().union(*(set(row['axioms']) for row in rows))
assert set(summary['distinct_axioms']) <= allowed
for helper in ('analytic_lowerTrack_window_bounds', 'analytic_translatedData_uniform_confinement'):
    found = [row for row in rows if row['name'].endswith('.' + helper)]
    assert len(found) == 1 and found[0]['private'] is True

consumer = json.loads((base / 'contract-probe/receipt.json').read_text())
assert consumer['exit_code'] == 0 and consumer['passed'] is True
assert consumer['warningAsError'] is True
assert '-DwarningAsError=true' in consumer['command']
assert consumer['inputs_unchanged'] is True and consumer['before'] == consumer['after']
assert consumer['source_sha256'] == probe_hash
assert sha(base / 'helpers/AllNeckContractCheck.lean') == probe_hash
assert sha(Path('/tmp/jain-c1c23a72-build/AllNeckContractCheck.lean')) == probe_hash
assert consumer['compiler_sha256'] == manifest['compiler_sha256']
consumer_log = base / 'contract-probe/compiler.log'
assert sha(consumer_log) == consumer['log_sha256']
for path, digest in consumer['before'].items():
    if '/.lake/build/lib/lean/' in path:
        local = base / 'fresh-artifacts' / path.split('/.lake/build/lib/lean/', 1)[1]
    elif path.endswith('/AllNeckContractCheck.lean'):
        local = base / 'helpers/AllNeckContractCheck.lean'
    elif path.endswith('/lean'):
        assert digest == manifest['compiler_sha256']
        continue
    else:
        relative = path.rsplit('/unit-vector-flows-lean/', 1)[1]
        local = base / 'proof-source' / relative
    assert sha(local) == digest, path
assert consumer['all_six_artifacts'] is True and len(consumer['artifacts']) == 6
for path, digest in consumer['artifacts'].items():
    assert sha(base / 'contract-probe' / Path(path).name) == digest, path
heads = [
    'JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_exists_uniform_correction_bound',
    'JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_selected_translatedData_analytic_correction_bound_on_ball',
    'JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_selected_family_analytic_correction_bound_on_ball',
]
observed = {
    name: [axiom.strip() for axiom in axioms.split(',') if axiom.strip()]
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", consumer_log.read_text())
}
assert set(observed) == set(heads)
assert all(set(axioms) <= allowed for axioms in observed.values())
assert observed == consumer['observed_axioms']

record = {
    'schema': 'c1c23a72-independent-referee-final-artifact-review/v1',
    'passed': True,
    'source_commit': manifest['source_commit'],
    'run_id': manifest['run_id'],
    'artifact_id': 16052889251,
    'reviewed_source_sha256': source_checks,
    'strict_owned_receipts': receipt_checks,
    'actual_origin_audit': summary,
    'origin_inventory': origins,
    'required_public_heads': expected_heads,
    'private_confinement_helpers_audited': True,
    'consumer': {
        'source_sha256': probe_hash, 'exit_code': 0,
        'inputs_unchanged': True, 'input_hashes_checked': len(consumer['before']),
        'output_parts_checked': 6, 'warningAsError': True,
        'observed_axioms': observed, 'full_moving_signatures_manually_reviewed': True,
        'uniform_sequence_consequence_compiled': True,
        'receipt_sha256': sha(base / 'contract-probe/receipt.json'),
        'log_sha256': consumer['log_sha256'], 'seconds': consumer['elapsed_seconds'],
    },
    'source_only_mathematical_acceptance': True,
    'original_actions_promoted': [],
    'original_action_qualification': review['same_family_identification_blocker'],
    'separate_binding_review': '/tmp/jain-c1c23a72-build/strict-evidence-47806765541-local-binding-review.json',
}
output = Path('/tmp/jain-c1c23a72-build/referee-final-artifact-review.json')
output.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({
    'passed': True, 'source_files': len(source_checks),
    'strict_owned_receipts': len(receipt_checks), 'audit': summary,
    'consumer_inputs_checked': len(consumer['before']),
    'consumer_output_parts_checked': 6, 'report': str(output),
}))
