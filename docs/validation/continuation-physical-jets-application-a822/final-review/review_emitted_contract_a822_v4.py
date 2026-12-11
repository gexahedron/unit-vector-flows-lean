"""Bind a human original-contract review to actual immutable emitted audit records.

Read-only Git/ZIP inspection. Writes review records outside the repository only.
This script's syntactic assertions do not themselves prove mathematical fidelity;
the accompanying narrative records the human/model review of the complete types.
"""
from pathlib import Path
import collections
import hashlib
import json
import re
import subprocess
import zipfile

ROOT = Path('/home/agent/jain-a822')
REPO = ROOT / 'repo'
REVIEW = ROOT / 'review'
PROOF = 'e5c73b8dd1ce617983554552d2610fa97e990345'
CONTROLLER = '251a6509ae5ad8a470f965a1a6faaa5f8b52b843'
ZIP_SHA = 'f41d525f6d27472a4cf856fa3a93ab5331bfa4e1615cc6bc83dc64bffc200d02'
AUDIT_MEMBER = 'runs/1796836010047703032/logs/JainFirst.Unconditional.ContinuationJets.ApplicationAudit.log'
AUDIT_SHA = '7202b488b14d60e17221d4f017682f98165c7dada5a7b3ad7966be23f12ba6c8'
PREFIX = 'CONTINUATION_PHYSICAL_JETS_APPLICATION_'
NAMESPACE = 'JainFirst.Unconditional.ContinuationJets.'
ACTION = 'continuation-maps--breaking-physical-jets'
NEEDS = ['continuation-maps--breaking-' + x for x in (
    'coherent-corrections', 'smooth-recovery', 'physical-equation', 'finite-energy')]
MODULES = ['CentralRecovery', 'CentralFixed', 'CentralMoving', 'CentralPaperGeometry',
    'CoherentFamilies', 'CompactApplication', 'EndpointEquation', 'EndpointJets',
    'EndpointPaperGeometry', 'Paper', 'PaperClosedLabels', 'RetainedFamilies']
CONTRACTS = ['nativeRecovery', 'PhysicalJetConvergence', 'CentralJetUpgrade',
    'NegativeJetUpgrade', 'PositiveJetUpgrade', 'NegativeFamilyPhysicalJets',
    'PositiveFamilyPhysicalJets', 'PaperPhysicalJets', 'CompactPhysicalJets', 'MovingPhysicalJets']
CASES = ['ordinary', 'compactPhysical', 'compactFinal', 'ordinaryToIncoming',
    'incomingToOrdinary', 'selectedCompact', 'ordinaryToSelectedIncoming',
    'selectedIncomingToOrdinary', 'selectedMoving']
sha = lambda b: hashlib.sha256(b).hexdigest()

def git_blob(path):
    return subprocess.check_output(['git', 'show', PROOF + ':' + path], cwd=REPO)

def file_sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()

assert file_sha(ROOT / 'hosted-fourth.zip') == ZIP_SHA
records = collections.defaultdict(list)
with zipfile.ZipFile(ROOT / 'hosted-fourth.zip') as archive:
    audit_bytes = archive.read(AUDIT_MEMBER)
    assert sha(audit_bytes) == AUDIT_SHA
    for line in audit_bytes.decode().splitlines():
        assert line.startswith(PREFIX), 'Unexpected non-audit output in fresh audit log'
        marker, payload = line.split(' ', 1)
        records[marker.removeprefix(PREFIX)].append(json.loads(payload))
    actual_counts = {kind: len(rows) for kind, rows in records.items()}
    assert actual_counts == {'PUBLIC': 44, 'CONTRACT': 10, 'DEPENDENCY_FIELD': 12,
        'AXIOMS': 217, 'ORIGIN': 12, 'TOTAL': 1}
    source_bytes = archive.read('verification-provenance/source.json')
    source = json.loads(source_bytes)
    assert source['proof_commit'] == PROOF and source['controller_commit'] == CONTROLLER
    assert source['producer_run_id'] == '48356443837' and source['producer_attempt'] == '1'
    manifest_path = 'ci/lean/contributions/continuation-physical-jets-application-a822.json'
    manifest_bytes = git_blob(manifest_path)
    manifest = json.loads(manifest_bytes)
    assert manifest['roots'] == [NAMESPACE + m for m in MODULES]
    assert manifest['audits'] == [NAMESPACE + 'ApplicationAudit']
    owned = []
    for module in manifest['roots'] + manifest['audits']:
        path = module.replace('.', '/') + '.lean'
        bound_bytes = archive.read('verification-provenance/bound-sources/' + path)
        digest = sha(bound_bytes)
        assert bound_bytes == git_blob(path) == (REPO / path).read_bytes()
        assert source['source_sha256_before'][path] == source['source_sha256_after'][path] == digest
        owned.append({'module': module, 'path': path, 'sha256': digest})

public = {r['name']: r for r in records['PUBLIC']}
contracts = {r['name']: r for r in records['CONTRACT']}
fields = {r['name']: r for r in records['DEPENDENCY_FIELD']}
assert len(public) == 44 and len(contracts) == 10 and len(fields) == 12
assert list(contracts) == [NAMESPACE + n for n in CONTRACTS]
assert collections.Counter(r['kind'] for r in public.values()) == {'theorem': 34, 'definition': 10}
audit_source = git_blob('JainFirst/Unconditional/ContinuationJets/ApplicationAudit.lean').decode()
required_source = audit_source.split('let required :', 1)[1].split('unless owners.size', 1)[0]
required = re.findall(r'\(`([^`\s,]+), `([^`\s,]+), "(definition|theorem)"\)', required_source)
assert len(required) == 44
assert [(r['name'], r['module'], r['kind']) for r in records['PUBLIC']] == required
assert {r['module'] for r in records['ORIGIN']} == set(manifest['roots'])
assert len({r['name'] for r in records['AXIOMS']}) == 217
assert all(set(r['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'} for r in records['AXIOMS'])
assert not any(r['kind'] == 'axiom' for r in records['AXIOMS'])
assert collections.Counter(r['kind'] for r in records['AXIOMS']) == {'theorem': 79, 'definition': 138}
assert collections.Counter(r['kind'] for r in fields.values()) == {'axiom': 11, 'definition': 1}
assert {r['module'] for r in fields.values()} == {
    'JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces', 'JainFirst.Floer.ContinuationCore'}

original_path = 'docs/validation/continuation-physical-jets-application-a822/original-action.json'
original_bytes = git_blob(original_path)
original = json.loads(original_bytes)
assert original['needs'] == NEEDS
milestones = json.loads(git_blob('blueprint/milestones.json'))
assert next(n for n in milestones['nodes'] if n['id'] == ACTION) == original
predecessors = {n['id']: n for n in milestones['nodes'] if n['id'] in NEEDS}

jet_body = contracts[NAMESPACE + 'PhysicalJetConvergence']['body']
assert '∀ (p : M) (A : Set (ℝ × ℝ)), IsCompact A' in jet_body
assert 'A ⊆ JainFirst.Floer.closedStrip ∩ v ⁻¹\'' in jet_body
assert '∀ (k : ℕ), TendstoUniformlyOn' in jet_body
assert 'iteratedFDerivWithin ℝ k' in jet_body and 'Filter.atTop A' in jet_body
assert '{ map := g,' in contracts[NAMESPACE + 'nativeRecovery']['body']
for family, sign in [('NegativeFamilyPhysicalJets', '-'), ('PositiveFamilyPhysicalJets', '+')]:
    body = contracts[NAMESPACE + family]['body']
    for text in ['∀ (N : ℝ) (hN : T.start ≤ N) (rate constant : ℝ)', '0 < rate',
                 '(state : (R : ℝ) → (hR : N ≤ R)', 'tube.region', 'sectionMap (state R hR) = 0',
                 'Real.exp (-(rate * R))', 'RecoveredMap', 'continuationTimeDerivative K',
                 'MeasureTheory.IntegrableOn', '(length : ℕ → ℝ)',
                 'Filter.Tendsto length Filter.atTop Filter.atTop', '∀ (hNeck : ∀ (n : ℕ), N ≤ length n)',
                 'PhysicalJetConvergence (fun (n : ℕ) => JainFirst.Floer.stripMap (g n).map)',
                 f'(z {sign} (length n, 0))) (JainFirst.Floer.stripMap u.map)']:
        assert text in body, (family, text)
    assert 'Classical.choose' not in body and 'Exists' not in body
paper_body = contracts[NAMESPACE + 'PaperPhysicalJets']['body']
assert re.findall(r'^  \| JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation\.(\w+)',
                  paper_body, flags=re.M) == CASES
assert paper_body.count('CompactPhysicalJets (T b)') == 8
assert 'MovingPhysicalJets (T c)' in paper_body and 'selectedMoving s he p b forward K' in paper_body
for name in ['paperPhysicalJets_of_nonnegative', 'paperPhysicalJets', 'retainedPaperPhysicalJets']:
    t = public[NAMESPACE + name]['type']
    assert 'PaperPhysicalJets' in t
    for excluded in ['CentralJetUpgrade', 'NegativeJetUpgrade', 'PositiveJetUpgrade',
                     'TendstoLocallyUniformlyOn', 'IsClosed', 'Isometry']:
        assert excluded not in t, (name, excluded)

runtime_path = REVIEW / 'hosted-fourth-evidence-review-v4-corrected.json'
runtime_bytes = runtime_path.read_bytes()
assert sha(runtime_bytes) == '9cf645e056a6ca15601fa5c9d7e6138a4309d0013350b814a94803c6fbf4859b'
runtime = json.loads(runtime_bytes)
assert runtime['status'] == 'compiler-evidence-integrity-passed'
assert runtime['proof_commit'] == PROOF and runtime['artifact_sha256'] == ZIP_SHA
assert not runtime['pending_roots']

assessments = [
 {'claim': 'Original retained data and map identity', 'accepted': True,
  'reason': 'The state-level bodies universally quantify the supplied T, every N at or above T.start, every positive rate and bound, and the original states in exactly T.frames. nativeRecovery has literal map := g; its arguments are the recovery, equation and energy of the same tube.map state. There is no existential choice, new correction, new phase, new weight, or new preglue.'},
 {'claim': 'The four predecessor conclusions are the complete remaining action conditions', 'accepted': True,
  'reason': 'Regional zero states with the exponential estimate come from the original coherent correction family; RecoveredMap supplies closed-strip smoothness, the original lower/upper traces and full input/output chords; the physical equation is for the original s-dependent K on openStrip; the finite-energy premise is its actual continuationDensity integrability. Extra slice/inverse/uniqueness clauses are not used to strengthen a premise or select another state. The proof applies to the already fixed coherent family.'},
 {'claim': 'Common choices and threshold preservation', 'accepted': True,
  'reason': 'Universal quantification over N, rate, constant and states lets the once-chosen common upstream values be instantiated simultaneously for every breaking. Only N >= T.start is required; any permitted threshold increase restricts the same original family. The proof constructs no replacement common choices.'},
 {'claim': 'Whole-sequence convergence of central and endpoint components', 'accepted': True,
  'reason': 'For every length : Nat -> Real with Tendsto length atTop atTop and every term above N, both components converge along Filter.atTop of that same sequence. Central maps are untranslated; the negative component is z - (length n,0), and the positive component is z + (length n,0). Neither a subsequence nor a phase-adjusted component appears in the output.'},
 {'claim': 'Every chart derivative and every admissible compact of the closed strip', 'accepted': True,
  'reason': 'PhysicalJetConvergence quantifies every chart centre p, every compact A contained in closedStrip intersect the preimage of that chart source under the limit, and every derivative order k. Its conclusion is TendstoUniformlyOn of iteratedFDerivWithin on closedStrip. Both boundary lines are included; the theorem is not restricted to interior compacts or order zero.'},
 {'claim': 'All nine paper constructors and moving directions', 'accepted': True,
  'reason': 'The emitted PaperPhysicalJets match has eight compact constructors and selectedMoving with its arbitrary forward Boolean. Each retained family member is quantified. CompactPhysicalJets and MovingPhysicalJets each include every matching negative and positive pair with the original full chord paths.'},
 {'claim': 'Generic analytic premises are discharged in the final paper theorem', 'accepted': True,
  'reason': 'Generic helpers intentionally expose C0 convergence, closed Lagrangian geometry, isometries and upgrade properties. The final public paper theorem exposes none of these additional premises: original exponential correction decay supplies C0; canonical compact and selected moving geometry supply the upgrades and properness; local exact endpoint windows supply autonomous graph equations only where valid. The final theorem retains only original selected paper data, the original weight, and the supplied frames before unfolding the four predecessor conditions.'},
 {'claim': 'Native dependency fields and endpoints remain faithful', 'accepted': True,
  'reason': 'All twelve emitted RecoveredMap/ContinuationStrip fields were read. Boundary conditions refer to original compact-strip coordinates, endpoint equalities retain the full time-dependent chords, and the equation/energy refer to the same map and original continuation datum. The eleven imported proof fields appear as hidden-body axiomInfo views, while map is a definition; this is separately justified by Lean AddDecl module export code and does not add an owned proof axiom.'},
 {'claim': 'Paper mismatch and vacuity review', 'accepted': True,
  'reason': 'No mismatch with the archived action or its four predecessor statements was found. The conclusion is not assumed in the final premises. Existence of the coherent correction family is intentionally still upstream: this review does not certify that predecessor or an unconditional Jain conjecture. Supplied geometry/weight/frame premises are the original retained paper interface, not a new convergence hypothesis.'},
]

def compact_record(row, text_key):
    return {k: row[k] for k in ('name', 'module', 'kind') if k in row} | {
        text_key + '_sha256': sha(row[text_key].encode()),
        text_key + '_characters': len(row[text_key]),
        'actual_fingerprint': row.get(text_key + '_fingerprint')}

report = {
 'schema': 'jain-a822-emitted-original-contract-review-v4',
 'verdict': 'accepted_original_action_implication_relative_to_its_four_original_predecessors',
 'contract_review_passed': True,
 'required_blueprint_status': 'conditional',
 'unconditional_action_or_Jain_conjecture_claim': False,
 'actual_blueprint_promotion_performed': False,
 'reviewer': 'paper_contract',
 'reviewer_relationship': 'Authored five central helper modules; independent of root action packaging and endpoint author. Reciprocal central-source reviews are separately preserved.',
 'proof_commit': PROOF, 'controller_commit': CONTROLLER,
 'producer_run_id': 48356443837, 'producer_attempt': 1, 'artifact_id': 16311777131,
 'artifact_zip_sha256': ZIP_SHA,
 'audit_member': AUDIT_MEMBER, 'audit_member_sha256': AUDIT_SHA,
 'audit_member_bytes': len(audit_bytes),
 'source_binding_member_sha256': sha(source_bytes),
 'manifest_sha256': sha(manifest_bytes),
 'original_action_path': original_path, 'original_action_sha256': sha(original_bytes),
 'original_prerequisite_ids_in_order': NEEDS,
 'prerequisite_statement_bindings': {n: sha(json.dumps({k: predecessors[n][k] for k in ('id','statement','assumptions','needs')},
     ensure_ascii=False, sort_keys=True).encode()) for n in NEEDS},
 'owned_source_bindings': owned,
 'actual_audit_record_counts': actual_counts,
 'actual_owned_declaration_kinds': dict(collections.Counter(r['kind'] for r in records['AXIOMS'])),
 'actual_owned_axioms': [],
 'actual_recursive_axiom_union': sorted({a for r in records['AXIOMS'] for a in r['axioms']}),
 'actual_imported_field_view_kinds': dict(collections.Counter(r['kind'] for r in fields.values())),
 'public_types_reviewed': [compact_record(r, 'type') for r in records['PUBLIC']],
 'definition_bodies_reviewed': [compact_record(r, 'body') for r in records['CONTRACT']],
 'dependency_field_types_reviewed': [compact_record(r, 'type') for r in records['DEPENDENCY_FIELD']],
 'all_nine_constructor_cases_in_order': CASES,
 'semantic_assessments': assessments,
 'runtime_integrity_review_path': str(runtime_path),
 'runtime_integrity_review_sha256': sha(runtime_bytes),
 'runtime_integrity_review_status': runtime['status'],
 'Lean_export_primary_source': {'path': '/home/agent/jain-0b33-toolchain/src/lean/Lean/AddDecl.lean',
     'sha256': file_sha('/home/agent/jain-0b33-toolchain/src/lean/Lean/AddDecl.lean'),
     'declaration': 'Lean.addDeclCore'},
 'method': 'Stream/read selected immutable ZIP members and Git blobs; inspect all actual public types, definition bodies and dependency field types; bind exact bytes. No Lean execution, no cache restore, no duplicate audit log, no repository mutation.',
 'limits': [
    'Mathematical fidelity is a review judgement of the actual emitted declarations, not a theorem proved by this Python script.',
    'Compiler/import/output/cache/API integrity is the separately bound runtime review; it was not independently re-executed by this contract review.',
    'The original four predecessor conclusions remain hypotheses of the accepted action. No existence theorem for a coherent family or unconditional proof of Jain is asserted.',
    'A real blueprint promotion still needs the freshly observed-main integration, unchanged builder, and real candidate scope guard.'],
 'review_script_sha256': file_sha(__file__),
}
json_path = REVIEW / 'emitted-original-contract-review-v4.json'
json_path.write_text(json.dumps(report, indent=2, ensure_ascii=False, sort_keys=True) + '\n')
md = f'''# Actual emitted original-contract review — fourth hosted proof

**Accepted:** the emitted theorem proves the original `continuation-maps--breaking-physical-jets` action relative to its **four original predecessor conclusions**. The appropriate blueprint result is **Conditional**. No mismatch requiring a paper change was found. This is not an unconditional proof of the predecessor actions or of Jain's conjecture.

## Exact checked result

- Proof commit: `{PROOF}`.
- Controller: `{CONTROLLER}`; hosted run `48356443837`, attempt `1`; artifact `16311777131`.
- Proof ZIP SHA256: `{ZIP_SHA}`.
- Actual fresh audit member: `{AUDIT_MEMBER}`; SHA256 `{AUDIT_SHA}`; {len(audit_bytes):,} bytes.
- Original archived action SHA256: `{sha(original_bytes)}`.
- Independent runtime integrity review: `hosted-fourth-evidence-review-v4-corrected.json`, SHA256 `{sha(runtime_bytes)}`, status `compiler-evidence-integrity-passed`.

I read the actual **44 public types, all 10 definition bodies, and all 12 imported recovery/native-strip field types**. The precise raw-text digests, names, module owners, kinds, source hashes and all nine constructor names are recorded in the accompanying JSON. Every one of the 13 bound source files matches both the immutable proof Git blob and the packet's before/after source hashes; the review did not use an assumed source inventory in place of emitted output.

The audit actually enumerates 217 declarations from the 12 owned implementation origins: 79 theorems and 138 definitions, including private and generated declarations. There are zero owned axiom declarations. Their recursive axiom union is exactly `propext`, `Classical.choice`, and `Quot.sound`. The 44 required public declarations consist of 34 theorems and 10 definitions.

## Original-contract assessment

'''
for item in assessments:
    md += '### ' + item['claim'] + '\n\n' + item['reason'] + '\n\n'
md += '''## Explicit remaining conditions

The four IDs remain in their original order:

'''+''.join(f'{i}. `{n}`.\n' for i,n in enumerate(NEEDS,1))+'''
These conditions are on the *same* supplied correction states and literal restored maps. The state-level implication requires the regional zero and exponential estimate, the original smooth recovery and boundary/full-chord conclusions, the original physical equation, and integrable continuation energy density. The whole-family application introduces no physical-convergence assumption, derivative bound, compact confinement premise, alternative correction, or reselected geometry. Original common values can be substituted into the universal state-level statement; the proof does not choose them again.

The right inverse, one-phase slice and local uniqueness are additional properties of the already chosen coherent family. This convergence implication does not need to use those extra properties. Omitting their use in the proof strengthens the implication; it does not change the supplied family or assert that it exists without its upstream proof.

## Imported field views and review limits

The actual imported field record reports eleven proof fields as `axiom` views and the native map projection as a definition. These are dependency views outside the owned origins. Installed Lean 4.36 `Lean/AddDecl.lean`, `addDeclCore`, explicitly produces `axiomInfo` export views for hidden theorem/definition bodies. The independently reviewed runtime correction preserves the failed earlier expectation and accepts only these exact imported field names/owners/types. The owned-origin audit remains unchanged and still has zero owned axioms and only Std3 recursive dependencies.

This review is independent of the action-packaging and endpoint authors. The reviewer earlier authored five central helpers, whose reciprocal source reviews are separately preserved. Mathematical fidelity here is an assessment of the complete actual emitted contracts and the bound source proof route. The runtime reviewer supplies the distinct standard-checker, fresh-receipt, import/output, source-closure and authenticated producer verification; this review did not rerun Lean or restore caches.

No blueprint metadata was edited, no remote artifact was published, and no new duplicate audit log was created. Final publication still requires current-main integration, the unchanged blueprint builder, and the reviewed scope guard on the exact real candidate. The accepted action retains its four original prerequisites and Conditional status.
'''
md_path = REVIEW / 'emitted-original-contract-review-v4.md'
md_path.write_text(md)
print(json.dumps({'verdict': report['verdict'], 'records': actual_counts,
    'report_json': {'path': str(json_path), 'sha256': file_sha(json_path)},
    'report_md': {'path': str(md_path), 'sha256': file_sha(md_path)},
    'script_sha256': file_sha(__file__)}, indent=2))
