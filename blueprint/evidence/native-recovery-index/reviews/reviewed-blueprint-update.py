#!/usr/bin/env python3
"""Apply reviewed evidence with unchanged action contracts and frozen geometry."""
import collections
import copy
import hashlib
import json
import re
import subprocess
from pathlib import Path

from finalize_native_evidence import NAMES, R, dump, sha

EVIDENCE = 'evidence/native-recovery-index.json'
KEY = 'nativeRecoveryIndex'
PREFIX = 'JainFirst/Pairwise/'
REPORT = ' The exact source checks, exhaustive axiom inventories and original-object reviews are recorded in evidence/native-recovery-index.json and evidence/native-recovery-index.md.'


def spec(text, *sources):
    return {'text': text, 'sources': sources}


UPDATES = {
    'mixed-regularity--native-quotient-coverage': spec(
        'For every nonempty stage, the full original regional-zero carrier now consists of actual native strips, and its map neighbourhood is homeomorphic to the corresponding original native strip neighbourhood. Every sufficiently small phase-zero solution is realized continuously and injectively in the original translation quotient. These constructions retain P, the original StageWeight and selectedSection, and include all nearby zeros rather than only a predesignated represented subset. Smooth native quotient-chart coverage, including the unresolved base-stage consumers, is still not established by this topological result.',
        ('NativeSelectedStageNativeRecovery', 'exists_selectedSection_nativeZeroHomeomorph'),
        ('NativeSelectedStageNativeSlice', 'exists_selectedStage_nativeForwardSlice')),
    'strip-compactness--regular-quotient-isolation': spec(
        'For every nonempty stage of the same P, original StageWeight and nonstationary native strip with surjective retained derivative, full index one implies isolation in the original native quotient. Conversely, isolation of that original orbit implies index one because every nearby phase-zero solution has an actual native realization. The retained-regular member therefore has isolated iff index-one on its complete original proper-stage native carrier. The broad action retains its Open status: its base-stage and full smooth-chart inputs have not been replaced by a narrowed proper-stage contract.',
        ('NativeSelectedStageRegularIsolation', 'selectedStage_isolated_of_index_one'),
        ('NativeSelectedStageIsolatedIndex', 'retainedRegular_selectedStage_isolated_iff_index_one')),
    'strip-compactness': spec(
        'Finiteness of the entire original isolated fibres remains Open. The new isolated-index equivalence and original fixed-index energy theorem give one nonnegative physical energy bound before varying the nonempty stage, full chord pair or member of its complete IsolatedStrip carrier. An actual generic member with this property is selected at the unchanged preselected weight, preserving the original member off the height stages. No compactness, finite subcarrier, energy cutoff or index-filtered replacement is assumed or inferred.',
        ('NativeSelectedStageIsolatedIndex', 'retainedRegular_selectedStage_isolated_quotient_uniform_energy_bound'),
        ('NativeSelectedStageIsolatedSelection', 'exists_selectedStageFamily_isolated_energy_bound')),
    'strip-gluing--stage-completed-correction': spec(
        'For every regular nonempty-stage matching native pair, the original RestoredErrorForEvery is now proved and applied to exactly retainedFrames. The already formalized retained uniform inverse and nonlinear estimate then construct actual zeros of that same restored-offset section at the original weight, with norm at most 2M times the centre defect and hence an exponential neck bound. Q, the correction, its original full region and its inverse-range Newton-ball uniqueness are retained. The complete finite assembly ranges over all nonempty stages, every original chord triple and the two entire original IsolatedStrip fibres; representatives and frames precede one common positive rate, inverse bound, radius, amplitude and neck threshold. It retains the same corrections when passing to common bounds and constructs their literal native strips, original class/energy sums and nonstationary quotient points. Its remaining finite-carrier input is exactly whole original isolated-fibre finiteness, still owned by strip-compactness. The empty-stage inverse/regularity and whether this broad action is required at that stage remain unresolved. Accordingly the existing all-required-stage action stays Open, with no silent narrowing to proper stages and no assertion of smooth neck dependence, global uniqueness or a collar.',
        ('NativeRestoredStageErrorTransfer', 'restoredErrorForEvery'),
        ('NativeRestoredStageCorrection', 'exists_retainedStage_corrections'),
        ('NativeRestoredStageCorrectionFinite', 'exists_retainedStageCorrectionFiniteData')),
    'strip-gluing--stage-class-addition': spec(
        'For every original nonempty-stage pair, the actual moving-chord preglue has the sewn original integral class after one eventual neck threshold. The proof constructs the end-fixing length clock and graph-brane retraction homotopy; radial contraction in the full original tube transfers that class to every regional zero. The literal native recovery and the actual retained Newton corrections therefore have the sum of the two original classes, preserving their order and signs, P, weight, frame, offset, full ends and chosen correction. The full finite-carrier assembly retains this same identity. This proves the proper-stage attachment, without a supplied class or physical-convergence premise. The broad all-stage action remains Open because its empty-stage application is not proved here.',
        ('NativeRestoredStageClass', 'eventually_retainedFrames_nativeStrip_class_add'),
        ('NativeRestoredStageCorrection', 'exists_retainedStage_native_corrections'),
        ('NativeRestoredStageCorrectionFinite', 'exists_retainedStageCorrectionFiniteData')),
    'gluing-convergence--proper-stage-total-energy': spec(
        'The proper-stage total-energy property is proved for the original correction family. The actual original sewing homotopy is transported by the full Hamiltonian flow, and the final-frame area identity cancels the complete matching middle-chord terms. Every sufficiently long-neck regional zero has exact original stripDensity energy equal to the sum of its two original component energies. Along every cofinal family of original retained-frame zeros this gives the stated total-energy convergence, with no additional energy, class or physical-convergence hypothesis. The Newton core constructs actual such zeros, and the complete finite assembly retains their exact native maps and original quotient energies; its direct tendsto_energy theorem applies to these constructed strips. Conditional is the application status under the unchanged blueprint inputs: the original common-neck correction family still relies on the whole isolated-fibre finiteness action, and broader preceding actions remain unfinished. There is no remaining proper-stage energy argument, and no energy-measure, all-jet, base-stage or collar conclusion is claimed.',
        ('NativeRestoredStageEnergyAdd', 'tendsto_retainedFrames_nativeStrip_energy'),
        ('NativeRestoredStageCorrectionFinite', 'tendsto_energy')),
    'strip-gluing--stage-smooth-recovery': spec(
        'The original supplied-zero proof is now assembled into an actual native Strip with the identical full compactified map. This constructor covers every stage for the same original RetainedFrames, which supplies the Hamiltonian alignment at the protected base. The new Newton construction supplies actual such zeros for proper-stage pairs, and its whole finite-carrier assembly retains the same corrections at one common neck threshold under the explicit entire isolated-fibre finiteness input. The broad action remains Conditional on its existing actual selected-correction input; no empty-stage zero existence or coherent smooth neck selection is inferred.',
        ('NativeRestoredStageNative', 'retainedFrames_nativeStrip'),
        ('NativeRestoredStageCorrection', 'retainedStageCorrection_nativeStrip')),
    'strip-gluing--stage-physical-equation': spec(
        'The unchanged literal regional-zero recovery is assembled into an actual native Strip whose equation field is the original Hamiltonian-perturbed physical equation. The proper-stage Newton construction supplies actual zeros of the same restored section, without changing P, weight, frame, tube, offset, full chords or physical map. Its finite assembly retains those corrections. The existing all-stage application remains Conditional on actual selected corrections; no base-stage zero construction is asserted.',
        ('NativeRestoredStageNative', 'retainedFrames_nativeStrip'),
        ('NativeRestoredStageCorrection', 'retainedStageCorrection_nativeStrip')),
    'strip-gluing--stage-finite-energy': spec(
        'The unchanged original-density regional-zero integrability proof now fills the energy field of an actual native Strip with the identical original physical map, for every stage of the supplied retained family. The new proper-stage Newton construction and complete finite assembly instantiate this with their actual same-frame corrections, retaining the original positive weight and full ends. The broad all-stage selected-family application remains Conditional on its existing correction-construction input. Whole isolated-fibre finiteness and empty-stage zero existence are not inferred.',
        ('NativeRestoredStageNative', 'retainedFrames_nativeStrip'),
        ('NativeRestoredStageCorrectionFinite', 'nativeStrip')),
    'glued-solution': spec(
        'Every retained local-S correction packet now has a constructed native Strip with exactly its original physicalMap. Original smoothness, the physical equation, full chord and brane boundaries and original physical finite energy fill its fields, using the same datum, positive weight, inverse family, offset, moving planes, tube radius and correction. There is no supplied native-strip or exact-map recovery premise. This assembly supplies the actual representative needed by the already proved smooth-recovery action; global uniqueness, neck smoothness and collars remain separate.',
        ('NativeTrineCorrectionRecovery', 'nativeStrip')),
    'strip-gluing--native-finite-energy': spec(
        'The checked original physical-energy proof is now used to construct the energy field of every original local-S correction nativeStrip. Its map is literally C.physicalMap at the original positive weight, without a separately supplied recovery or energy premise. The finite-family construction preserves the whole original carrier and all selected correction packets.',
        ('NativeTrineCorrectionRecovery', 'nativeStrip'),
        ('NativeTrineCorrectionFinite', 'recoveredStrip')),
    'strip-gluing--trine-class-addition': spec(
        'The original class identity now holds for the constructed nativeStrip of every retained local-S correction. Its literal map is C.physicalMap, so the existing original-map class theorem applies without a supplied native-recovery premise. The same accepted finite family retains its original class equality and correction packets.',
        ('NativeTrineCorrectionInvariants', 'eventually_nativeStrip_class_eq_add'),
        ('NativeTrineCorrectionFinite', 'recoveredStrip_class')),
    'strip-gluing--trine-native-weight-product': spec(
        'The original native coefficient identity is instantiated on the constructed literal nativeStrip and on the entire same finite family. Character multiplication follows from the unchanged integral-class addition, retaining original datum, ordered ends, characters, weight and correction packets; no independently supplied native recovery is needed.',
        ('NativeTrineCorrectionInvariants', 'eventually_nativeStrip_weight_eq_mul'),
        ('NativeTrineCorrectionFinite', 'recoveredStrip_weight')),
    'gluing-convergence--trine-exact-recovery-energy-addition': spec(
        'The exact original physical-energy addition is now instantiated on actual constructed native strips. For every original correction C its nativeStrip has literally C.physicalMap, and the whole finite family retains these same packets and its original quotient-energy sum. This removes the previously separate supplied-g and map-equality premises from the application, without changing its local-S scope.',
        ('NativeTrineCorrectionInvariants', 'eventually_nativeStrip_energy_eq_add'),
        ('NativeTrineCorrectionFinite', 'recoveredStrip_native')),
    'gluing-convergence--trine-exact-recovery-jets': spec(
        'The original all-spatial-derivative convergence on every compact closed-strip window is now instantiated on the actual nativeStrip of each retained local-S correction, along arbitrary cofinal neck filters and under the same two shifts. The original finite family needs no supplied native recovery. The resulting broken convergence is StripBrokenConverges, not FullConverges or a boundary collar, and no coherent smooth choice of neck corrections is asserted.',
        ('NativeTrineCorrectionConvergence', 'stripBrokenConverges_nativeCorrections')),
    'local-index-gluing--trine-exact-recovery-index-two': spec(
        'The actual constructed local-S native strips now supply the exact native-recovery input to the full retained native section/index theorem. The same before-datum cap, original positive weight, regularity and index-additivity witnesses are retained. The whole accepted source family uses the same F, parameters, rate, finite A and correction packets. No equality with the old splice derivative or globally coherent neck chart is inferred.',
        ('NativeTrineCorrectionInvariants', 'exists_trineHeight_family_uniform_nativeCorrectionIndex'),
        ('NativeTrineCorrectionFinite', 'recoveredStrip_native')),
    'collar-coverage--trine-exact-recovery-real-coordinate': spec(
        'The exact real-coordinate conclusion now applies to the actual recoveredStrip of every original finite-family correction, retaining its original native index, phase and quotient witnesses. The native map is constructed from that same A.corrections packet, without an external recovery. This is a local coordinate at each strip and does not construct a continuous or smooth gluing map in the neck parameter.',
        ('NativeTrineCorrectionFinite', 'recoveredStrip_curve')),
    'collar-coverage--trine-exact-recovery-compact-escape': spec(
        'The compact-escape theorem now concerns the actual recoveredStrip family on the complete original finite broken-pair carrier. One later common neck threshold avoids each prescribed original quotient compact set while preserving A, its representatives and all correction packets. No continuous proper neck map, injectivity, boundary coverage or collar is constructed.',
        ('NativeTrineCorrectionFinite', 'exists_neck_recoveredStrip_outside_compacts')),
}


def main():
    receipt = json.loads((R / 'blueprint' / EVIDENCE).read_text())
    assert receipt['status'] == 'PASS' and receipt['strictSources'] == len(NAMES)
    for row in receipt['strictChecks']:
        assert sha(R / row['path']) == row['sourceSHA256']
    mp = R / 'blueprint/milestones.json'
    data = json.loads(mp.read_text())
    before = copy.deepcopy(data)
    nodes = {n['id']: n for n in data['nodes']}
    assert set(UPDATES) <= nodes.keys()
    old_records = {k: copy.deepcopy(nodes[k]) for k in UPDATES}
    protected = {p: sha(R / p) for p in [
        'blueprint/frozen.json', 'blueprint/frozen_layout.json',
        'blueprint/frozen.lock.json', 'blueprint/layout_areas.json',
        'blueprint/template.html', 'blueprint/math-references.json',
        'paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex',
    ]}
    audit_path = R / 'blueprint/evidence/complete-source-audit.json'
    audit = json.loads(audit_path.read_text())
    for key, update in UPDATES.items():
        node = nodes[key]
        checks = []
        for module, declaration in update['sources']:
            path = PREFIX + module + '.lean'
            text = (R / path).read_text()
            matches = list(re.finditer(r'\b(?:theorem|def|structure)\s+(?:[A-Za-z0-9_]+\.)*' + re.escape(declaration) + r'\b', text))
            assert matches, ('Missing exact declaration', path, declaration)
            line = text[:matches[0].start()].count('\n') + 1
            if path not in node['files']:
                node['files'].append(path)
            checks.append({'path': path, 'declaration': declaration, 'line': line,
                'sourceSha256': sha(R / path), 'materialHypotheses': update['text']})
        node['evidence'] = update['text'] + REPORT
        if key == 'gluing-convergence--proper-stage-total-energy':
            assert node['status'] == 'open'
            node['status'] = 'conditional'
            node['conditionalOn'] = [{
                'node': 'strip-gluing--stage-smooth-recovery',
                'hypothesis': 'Retain the actual original proper-stage completed correction family at a common neck threshold, with its same P, positive weight, retained frames, offsets, full chord paths and literal native maps. The new finite construction supplies this family once the entire original isolated fibres are finite; that finiteness remains an upstream action.',
            }]
        reviewed = audit['activeContracts'][key]
        reviewed['reviewBasis'] = list(dict.fromkeys(reviewed['reviewBasis'] + [KEY]))
        reviewed['sourceChecks'].extend(checks)
        audit['sourceSha256'].update({c['path']: c['sourceSha256'] for c in checks})
        canonical = {k: v for k, v in node.items() if k not in {
            'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}}
        reviewed['nodeSha256'] = hashlib.sha256(json.dumps(
            canonical, ensure_ascii=False, sort_keys=True).encode()).hexdigest()
    summary = {
        'date': '2026-12-05', 'baseMain': receipt['baseMain'],
        'actions': list(UPDATES),
        'statusChanges': {'gluing-convergence--proper-stage-total-energy': 'open -> conditional'},
        'addedActions': [], 'retiredActions': [], 'arrowsAdded': 0, 'arrowsRemoved': 0,
        'evidence': EVIDENCE, 'strictSources': receipt['strictSources'],
        'audit': {k: receipt['audit'][k] for k in [
            'implementationOrigins', 'audits', 'declarations',
            'privateDeclarations', 'requiredPublicHeads']},
        'scope': 'Actual original native recoveries, proper-stage isolation iff retained index one and whole isolated-carrier energy, universal same-frame error transfer, actual retained Newton corrections and full finite-carrier assembly under explicit whole-fibre finiteness, and original class/exact energy/convergence. Base, finite compactness, smooth quotient coverage, coherent neck dependence, collars, geometric boundary counts and the final graph theorem remain separate.',
        'statementsAssumptionsWitnessesTitlesInputsAndGeometryUnchanged': True,
    }
    data['meta'][KEY] = summary
    audit[KEY] = summary
    audit['statusCounts'] = dict(collections.Counter(n['status'] for n in data['nodes']))
    for row in receipt['strictChecks']:
        audit['sourceSha256'][row['path']] = row['sourceSHA256']
    catalogue_path = R / 'blueprint/atomic/catalogue.json'
    catalogue = json.loads(catalogue_path.read_text())
    catalogue['nodes'] = [copy.deepcopy(nodes[n['id']]) if n['id'] in UPDATES else n
                          for n in catalogue['nodes']]
    catalogue['sourceEvidence'][KEY] = summary
    manifest_path = R / 'blueprint/atomic/manifest.json'
    manifest = json.loads(manifest_path.read_text())
    manifest[KEY] = summary
    for b, a in zip(before['nodes'], data['nodes']):
        assert b['id'] == a['id']
        for field in ['id', 'title', 'statement', 'assumptions', 'witnesses', 'needs', 'group']:
            assert b.get(field) == a.get(field), ('contract change', b['id'], field)
        if b['id'] not in UPDATES:
            assert b == a
    dump(mp, data)
    dump(audit_path, audit)
    dump(catalogue_path, catalogue)
    dump(manifest_path, manifest)
    transition = {**summary, 'before': old_records,
        'after': {k: nodes[k] for k in UPDATES}, 'protectedSHA256': protected,
        'statusCountsBefore': dict(collections.Counter(n['status'] for n in before['nodes'])),
        'statusCountsAfter': audit['statusCounts']}
    dump(R / 'blueprint/evidence/native-recovery-index.blueprint-transition.json', transition)
    assert all(sha(R / p) == digest for p, digest in protected.items())
    print(json.dumps({'updatedActions': len(UPDATES), 'statusChanges': summary['statusChanges']}))


if __name__ == '__main__':
    main()
