#!/usr/bin/env python3
"""Assemble this reviewer's completed, evidence-bound semantic review receipt.

This writes review documents only. It does not run Lean or change any repository
metadata, and its assertions are receipt consistency checks rather than a new
mathematical acceptance gate.
"""
from pathlib import Path
import collections
import gzip
import hashlib
import json

ROOT = Path('/home/agent/jain-ea06/final-acquisition-48474703915/attempt-2')
OUT = Path('/home/agent/jain-ea06/semantic-review')
STREAM = ROOT / 'verification-v6-report.json.streamed'
NS = 'JainFirst.Unconditional.ContinuationInjectivity.'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def pinned_json(path, expected):
    data = path.read_bytes()
    assert digest(data) == expected, path.name
    return json.loads(data)

report_hash = '856445513c4db0b24b010eee6ef5734c385126fa270cfafc0dde693692509b71'
index_hash = 'cfafba6ad7c20533ab37ce08fcd7aa4ea732ccfcc9f524c2133b07e2b2a1e4aa'
view_hash = '2b46680c660f7eece9f534bda0ae5eb6690c2d9c37a2f98f1ccf081139ad4da0'
report = pinned_json(ROOT / 'verification-v6-report.json', report_hash)
index = pinned_json(STREAM / 'index.json', index_hash)
views = pinned_json(OUT / 'actual-views/expression-reference-views.json', view_hash)
invocation = pinned_json(ROOT / 'verification-v6-invocation.json',
    '782e0aa45f3886f30de56466f42a48a319fb4f6344d8236dba0bbc613e86bfa2')
assert invocation['exit_code'] == 0 and invocation['verifier_source_stable']
assert invocation['report_sha256'] == report_hash
assert report['proof_commit'] == '464dd537240853d278e3bb76c383ebbff0ecc14e'
assert report['controller_commit'] == '6c8aa9aa9fa9ab6875ca314c1234461663f23892'
assert int(report['hosted_run']) == 48474703915 and int(report['attempt']) == 2
assert report['seven_prerequisites_passed'] and report['thirteen_owned_fresh_roots_passed']
assert report['github_run_conclusion'] == 'success'
assert views['all_fields_consumed_and_hashed_completely']
assert views['actual_index_sha256'] == index_hash
assert views['actual_v6_report_sha256'] == report_hash
assert views['decoded_field_bytes_read'] == 2867748132
assert not views['model_expression_truncation_used']

decls = index['audit_records']
assert len(decls) == len(views['views']) == 146
by_name = {a['name']: a for a in decls}
view_by_name = {a['name']: a for a in views['views']}
assert set(by_name) == set(view_by_name)
required = []
field_count = 0
for a in decls:
    view = view_by_name[a['name']]
    for field in ['full_type', 'required_type', 'definition_body']:
        if a[field + '_sha256'] is not None:
            field_count += 1
            assert view['fields'][field]['sha256'] == a[field + '_sha256']
            assert view['fields'][field]['bytes'] == a[field + '_bytes']
    if a['required_public']:
        assert report['exact_pinned_audit_required_heads'][a['name']] == {
            'module': a['module'], 'kind': a['kind']}
        assert a['full_type_sha256'] == a['required_type_sha256']
        required.append({k: a[k] for k in [
            'name', 'module', 'kind', 'line', 'full_type_bytes',
            'full_type_sha256', 'required_type_sha256',
            'definition_body_bytes', 'definition_body_sha256', 'raw_json_sha256']})
assert field_count == 285 and len(required) == 66
assert len(report['exact_pinned_audit_required_heads']) == 66

origin_rows = []
declaration_lines = {a['line'] for a in decls}
actual_summary = None
for p in sorted((STREAM / 'audit-records').glob('*.json.gz')):
    line = int(p.name.split('.')[0])
    if line in declaration_lines:
        continue
    raw = gzip.decompress(p.read_bytes())
    assert len(raw) < 1024
    row = json.loads(raw)
    if 'module' in row:
        row_decls = [a for a in decls if a['module'] == row['module']]
        assert len(row_decls) == row['declarations']
        assert sum(a['required_public'] for a in row_decls) == row['required_public']
        assert sum(a['definition_body_sha256'] is not None for a in row_decls) == row['definition_bodies']
        origin_rows.append(dict(row, line=line, raw_json_sha256=digest(raw)))
    else:
        assert actual_summary is None
        actual_summary = row
assert actual_summary == report['audit_summary']
assert len(origin_rows) == actual_summary['origins'] == 12
for key in ['declarations', 'required_public', 'definition_bodies', 'private']:
    assert sum(r[key] for r in origin_rows) == actual_summary[key]
assert actual_summary['distinct_axioms'] == ['Quot.sound', 'Classical.choice', 'propext']
for key in ['no_owned_axioms', 'no_partial', 'no_sorry', 'no_unsafe']:
    assert actual_summary[key]

field_meanings = [
    ('threshold', 'definition', 'Original correction-family threshold.'),
    ('start_le', 'theorem', 'The original frame ray begins no later than that threshold.'),
    ('rate', 'definition', 'The original exponential decay rate.'),
    ('constant', 'definition', 'The original exponential correction-bound constant.'),
    ('rate_pos', 'theorem', 'The original decay rate is positive.'),
    ('state', 'definition', 'The same supplied correction state in the original frames at every neck.'),
    ('regional', 'theorem', 'That state lies in the original frame tube region.'),
    ('norm_le', 'theorem', 'Its source norm obeys the original exponential bound.'),
    ('referenceNeck', 'definition', 'The original reference neck, belonging to the same supplied family.'),
    ('reference_start', 'theorem', 'The reference neck lies on the same original frame ray.'),
    ('test', 'definition', 'The original compactly supported physical phase test.'),
    ('chart', 'definition', 'The original reference chart.'),
    ('chart_source', 'theorem', 'Its source is the full original strip times the full original tube-radius ball.'),
    ('chart_graph', 'theorem', 'Its graph is exactly the augmented tube of the same original reference frame.'),
    ('centre', 'theorem', 'On the original test support, that tube is centred at the same autonomous strip.'),
    ('normalized', 'theorem', 'The original test, frame and longitudinal tangent have normalized integral one.'),
    ('functional', 'definition', 'The original source phase functional at every neck.'),
    ('pullback', 'theorem', 'The original whole-region functional pullback equals the fixed physical phase.'),
    ('slice', 'theorem', 'The same correction state satisfies the original zero-phase equation.'),
]
original_fields = []
for name, kind, meaning in field_meanings:
    a = by_name[NS + 'OriginalSlicedCorrections.' + name]
    assert a['required_public'] and a['kind'] == kind
    original_fields.append({'field': name, 'kind': kind, 'meaning': meaning,
        'full_type_sha256': a['full_type_sha256'],
        'definition_body_sha256': a['definition_body_sha256']})
assert collections.Counter(x['kind'] for x in original_fields) == {'definition': 8, 'theorem': 11}

paper_cases = [
    'ordinary', 'compactPhysical', 'compactFinal', 'ordinaryToIncoming',
    'incomingToOrdinary', 'selectedCompact', 'ordinaryToSelectedIncoming',
    'selectedIncomingToOrdinary', 'selectedMoving']
paper_body = view_by_name[NS + 'PaperNeckInjectivity']['fields']['definition_body']
paper_refs = paper_body['constant_references']
assert paper_refs[NS + 'CompactNeckInjectivity'] == 8
assert paper_refs[NS + 'MovingNeckInjectivity'] == 1
for case in paper_cases:
    found = [(k, v) for k, v in paper_refs.items() if k.endswith('.PaperContinuation.' + case)]
    assert len(found) == 1 and found[0][1] == 1, case

source_rows = {}
for name in ['Alignment', 'RetainedAlignment', 'PhysicalMaps', 'Injectivity',
             'ManifoldShiftIntegral', 'PhaseKernel', 'ReferenceDerivative',
             'KernelPhase', 'SameReference', 'RetainedInjectivity',
             'RetainedFamilies', 'Paper', 'Audit']:
    path = 'JainFirst/Unconditional/ContinuationInjectivity/' + name + '.lean'
    member = index['members']['source/' + path]
    source = gzip.decompress((STREAM / member['gzip_path']).read_bytes())
    assert digest(source) == member['sha256'] == report['pinned_git_sources'][path]['sha256']
    assert len(source) == member['bytes']
    source_rows[path] = {k: report['pinned_git_sources'][path][k] for k in ['git_blob', 'sha256']}

semantic_heads = []
for name in ['OriginalSlicedCorrections.map', 'OriginalSlicedCorrections.NeckInjective',
             'NegativeFamilyNeckInjectivity', 'PositiveFamilyNeckInjectivity',
             'CompactNeckInjectivity', 'MovingNeckInjectivity', 'PaperNeckInjectivity',
             'exists_same_reference_phase_unique_small_shift',
             'negative_retained_neck_injective', 'positive_retained_neck_injective',
             'paperNeckInjectivity', 'retainedPaperNeckInjectivity']:
    a = by_name[NS + name]
    semantic_heads.append({k: a[k] for k in ['name', 'kind', 'line', 'full_type_bytes',
        'full_type_sha256', 'definition_body_bytes', 'definition_body_sha256']})

receipt = {
    'schema': 'ea06-independent-actual-original-contract-acceptance/v1',
    'repository': 'gexahedron/unit-vector-flows-lean',
    'action': 'continuation-maps--breaking-injectivity',
    'result': 'accepted',
    'acceptance_scope': 'Independent mathematical and original-contract acceptance of the compiled deduction from the original correction and phase fields; conditional action disposition only.',
    'reviewer': 'claims_review',
    'proof_commit': report['proof_commit'],
    'controller_commit': report['controller_commit'],
    'hosted_run': 48474703915,
    'attempt': 2,
    'github_artifact_id': 16369690795,
    'github_run_conclusion': 'success',
    'archive_sha256': report['archive_sha256'],
    'archive_bytes': report['archive_bytes'],
    'outer_zip_sha256': report['outer_zip_sha256'],
    'outer_zip_bytes': 130418381,
    'verifier_source_sha256': invocation['verifier_sha256'],
    'verifier_report_sha256': report_hash,
    'verifier_invocation_sha256': '782e0aa45f3886f30de56466f42a48a319fb4f6344d8236dba0bbc613e86bfa2',
    'verifier_exit_code': 0,
    'streamed_index_sha256': index_hash,
    'compiler_and_provenance': {
        'seven_prerequisites_passed': True,
        'thirteen_owned_fresh_roots_passed': True,
        'owned_output_facets': 78,
        'prerequisite_output_facets': 42,
        'project_source_graph_modules': report['project_source_graph_modules'],
        'inherited_project_modules': report['inherited_project_modules'],
        'runtime_entries': report['runtime_entries'],
        'external_library_entries': report['external_library_entries'],
        'all_compiler_import_artifacts_reconciled': report['all_compiler_import_artifacts_reconciled'],
        'controller_files': report['controller_files'],
        'qualification_note': 'Uses the separately reviewed, actually successful V6 provenance reconciliation; no second compiler run or new trust exception.'},
    'actual_audit_summary': actual_summary,
    'actual_origin_rows': origin_rows,
    'required_public_kind_counts': dict(collections.Counter(x['kind'] for x in required)),
    'all_required_public_heads': required,
    'exact_owned_sources': source_rows,
    'full_expression_review': {
        'actual_fields_consumed_and_rehashed': 285,
        'actual_declarations': 146,
        'decoded_bytes_consumed': 2867748132,
        'view_source_sha256': '68291f025f2e9a2a7011581018e9a96165e8fb86326ab59e90d4e75b4c60e694',
        'view_source_independent_review_sha256': 'd1f3c616565aa6d1f3ede133073be32a7fd09995d5fd7cebf59fa891b245c82d',
        'views_sha256': view_hash,
        'views_gzip_sha256': 'fca784a7eef41466e049ece114fd8e5cb0000228885b1ee50829f387dd2df5f9',
        'views_gzip_bytes': 75203,
        'model_expression_truncation_used': False,
        'scope': 'Every full_type, required_type and definition_body stream is losslessly retained, completely consumed and hash-bound. Lexical reference views assist navigation; they are not an Expr checker. Mathematical acceptance combines the independently reviewed original contract and exact compiled sources with actual originating types, expanded definition bodies and the exhaustive axiom/origin audit.',
        'required_type_note': 'The Audit required_type field is a duplicate complete export of the actual type for required heads, not an independently elaborated expected signature. Its equality is not treated as independent mathematical evidence; the original-contract correspondence is reviewed separately.'},
    'original_contract': {
        'original_node_sha256': '3f633d823754d9264ac91f4702e0b83522634e514f43b3d04d8ab0d59e3842c1',
        'prior_independent_original_contract_review_sha256': 'e4f6ee5721bd310d752ad6ab2f1ed7b065b892e8346cfd2929b8489eb0660b7d',
        'record': NS + 'OriginalSlicedCorrections',
        'all_original_fields': original_fields,
        'literal_map': 'The original supplied frame tube applied to the same supplied correction state, without a quotient or a replacement solution.',
        'conclusion': 'For each allowed breaking and supplied original data, there exists a later neck threshold B at least the original threshold such that equality of the literal physical maps at R and R-prime on that later ray implies R = R-prime.',
        'preserved_data': ['supplied frame family', 'same correction states', 'initial correction threshold', 'decay rate and constant', 'full original endpoints', 'original weight', 'reference neck in the same family', 'original full-radius reference chart', 'original test and normalized covector', 'original whole-region phase pullback', 'original zero-phase state equation'],
        'only_later_threshold_chosen': True,
        'threshold_is_per_breaking': True,
        'uniform_threshold_over_all_breakings_claimed': False,
        'original_nonstationarity_condition_preserved': True,
        'additional_final_uniqueness_injectivity_or_convergence_input': False,
        'same_reference_phase_is_derived_locally_unique': True,
        'all_case_constructor_names': paper_cases,
        'compact_cases': 8,
        'moving_cases': 1,
        'both_breaking_signs_and_supplied_moving_direction_preserved': True,
        'all_case_actual_body_sha256': paper_body['sha256'],
        'all_case_actual_body_bytes': paper_body['bytes'],
        'phase_signs': {
            'negative_raw_exterior': 'u(s + R, t)',
            'positive_raw_exterior': 'u(s - R, t)',
            'negative_recentering': 'shiftedPhysicalMap R',
            'positive_recentering': 'shiftedPhysicalMap (-R)',
            'physical_shift': 'physicalShift a m(z) = m(z - (a, 0))',
            'auxiliary_integral': 'F(r,m) integrates K(z,m(z + (r,0))); its normalized reference derivative in r is +1.',
            'literal_phase_parameter': 'The phase of physicalShift a is F(-a,m), with normalized reference derivative -1 in a. KernelPhase compares the roots -a and -b.'},
        'semantic_heads': semantic_heads,
        'paper_mismatch_found': False,
        'paper_amendment_required_for_this_deduction': False},
    'disposition': {
        'recommended_status': 'conditional',
        'conditionalOn': ['continuation-maps--breaking-coherent-corrections', 'continuation-maps--breaking-phase-slice'],
        'retain_all_original_needs': ['continuation-maps--breaking-coherent-corrections', 'continuation-maps--breaking-phase-slice', 'continuation-maps--breaking-smooth-recovery', 'continuation-maps--breaking-physical-jets'],
        'original_statement_and_witnesses_must_remain_unchanged': True,
        'extra_mathematical_adapter_premise': False,
        'producer_construction_claimed': False,
        'compiled_direct_peer_import_adapter_claimed': False,
        'limitation': 'The accepted deduction consumes the original producer fields. Their construction, and compilation of a direct adapter importing the separately owned producer developments, are not claimed. Their source-level structural projection was independently reviewed. This is not an unconditional proof of the entire Jain conjecture.',
        'reviewer_changed_blueprint_or_status': False,
        'remaining_publication_gate': 'Parent must apply only the reviewed target metadata delta, retain all peer changes, and obtain the independent final full rendered-page and source-audit comparison before publication.'},
    'current_main_source_compatibility': {
        'reviewed_main': 'bb6957099011e07b7776e223e38c2c3403485c2c',
        'review_sha256': '9c12bbb9032f8280885ed4e188c92e66a31b24113d4b4545658bef8abd6ca811',
        'original_inputs_unchanged': 3096,
        'paper_tree': '85edb565b6aaf3b0ab24785e317ec7f807007a30',
        'blueprint_tree': 'ca26b314eca97a92e277ab8b9c2cd244d43f3620',
        'target_and_four_original_needs_unchanged': True}
}
data = (json.dumps(receipt, indent=2, ensure_ascii=False) + '\n').encode()
path = OUT / 'original-contract-acceptance.json'
path.write_bytes(data)
print(path.name, len(data), digest(data))
