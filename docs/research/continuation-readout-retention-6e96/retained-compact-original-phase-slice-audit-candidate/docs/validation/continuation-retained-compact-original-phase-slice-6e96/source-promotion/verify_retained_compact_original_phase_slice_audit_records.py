#!/usr/bin/env python3
"""Read-only consistency review of the frozen ten-owner RETAINED_COMPACT_ORIGINAL_PHASE_SLICE audit.

No Lean/Lake process is run. This checks original emitted records against the
reviewed source inventory. It is not a compiler receipt verifier or a substitute
for mathematical review of the full rendered types and definition bodies.
"""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import json
import re

AUDIT_SHA256 = 'a481b5bf87c44ff0729033d0bbf2c628be1e4946c017b502ce4d52116c78535f'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
PREFIX = 'RETAINED_COMPACT_ORIGINAL_PHASE_SLICE_'
TAGS = ['PUBLIC', 'PRIVATE', 'CONTRACT', 'STRUCTURE', 'STRUCTURE_CTOR',
        'STRUCTURE_FIELD', 'AXIOMS', 'ORIGIN', 'TOTAL']
NAME = r'[A-Za-z_0-9.]+'

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def natural(value, context):
    require(type(value) is int and value >= 0, 'Invalid natural number: ' + context)
    return value

def unique(rows, field):
    result = {r[field]: r for r in rows}
    require(len(result) == len(rows), 'Duplicate row key: ' + field)
    return result

def rendered(row, field, context):
    value = row[field]
    require(isinstance(value, str) and value and not any(s in value for s in ['⋯', '…', '...']),
            'Absent or truncated rendering: ' + context)
    natural(row[field + '_fingerprint'], context + ' fingerprint')
    if field == 'type':
        require(isinstance(row['level_parameters'], list) and
                all(isinstance(p, str) for p in row['level_parameters']), 'Invalid universe list: ' + context)
    return {**row, 'rendered_' + field + '_sha256': sha(value.encode())}

def inventory(source):
    require(sha(source.encode()) == AUDIT_SHA256, 'Audit source differs from independently reviewed bytes')
    def section(start, stop):
        require(source.count('let ' + start + ' :') == 1 and source.count('let ' + stop + ' :') == 1,
                'Ambiguous source inventory section')
        return source.split('let ' + start + ' :', 1)[1].split('let ' + stop + ' :', 1)[0]
    def names(text):
        return re.findall(r'`(' + NAME + ')', text)
    def triples(text):
        rows = re.findall(r'\(`(' + NAME + r'),\s*`(' + NAME + r'),\s*"(theorem|definition|inductive)"\)', text)
        result = {name: {'module': owner, 'kind': kind} for name, owner, kind in rows}
        require(len(result) == len(rows), 'Duplicate source declaration contract')
        return result
    owners = names(section('owners', 'required'))
    public = triples(section('required', 'contractDefinitions'))
    public_bodies = names(section('contractDefinitions', 'requiredPrivate'))
    private = triples(section('requiredPrivate', 'privateContractDefinitions'))
    private_bodies = names(section('privateContractDefinitions', 'structureContracts'))
    structures = {}
    require(source.count("  let privateContractDefinitions : Array Name := #[`JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetFibreNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointStateNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedKernelStateNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedZeroStateNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_autonomousGeometry, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_physicalReadout, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedAuxiliaryPhaseStateNormedSpace, `JainFirst.Pairwise.NativeRelativeContinuationSection.retainedIsolatedIndexStateNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetFibreNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexStateNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetFibreNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseStateNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetFibreNormedSpace, `JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceStateNormedSpace]\n") == 1 and
            source.count('  let structureContracts : Array (Name × Name × Array Name × Array Name) := #[]\n') == 1,
            'Unexpected private-definition or structure contract inventory')
    require(len(owners) == len(set(owners)) == 10 and len(public) == 27 and len(private) == 42,
            'Explicit source inventory size differs')
    require(Counter(r['kind'] for r in public.values()) == {'theorem': 21, 'definition': 6},
            'Public source kinds differ')
    require(Counter(r['kind'] for r in private.values()) == {'theorem': 24, 'definition': 18},
            'Private source kinds differ')
    require(public_bodies == [
        'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousOperatorAt',
        'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousIndexAt',
        'JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.prescribedEndpointComparison',
        'JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.prescribedEndpointComparison',
        'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousOriginalPhaseAt',
        'JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPrescribedAutonomousOriginalPhaseSliceAt'] and private_bodies == [
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetFibreNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointStateNormedSpace',
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedKernelStateNormedSpace',
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedZeroStateNormedSpace',
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_autonomousGeometry',
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_physicalReadout',
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedAuxiliaryPhaseStateNormedSpace',
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedIsolatedIndexStateNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetFibreNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexStateNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetFibreNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseStateNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetFibreNormedSpace',
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceStateNormedSpace'],
            'Unexpected definition contract inventory')
    require({r['module'] for r in public.values()} == set(owners) and
            all(r['module'] in owners for r in private.values()), 'Unexpected contract origin')
    expected_private = {
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointFactFour': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointJetFibreNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointStateNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedTransport_cast': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.retainedPrescribedOperator_of_target': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperator', 'kind': 'theorem'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedTranslationFactFour': {'module': 'JainFirst.Pairwise.NativeRetainedCompactTranslationOrbit', 'kind': 'theorem'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedKernelFactFour': {'module': 'JainFirst.Pairwise.NativeRetainedCompactTranslationKernel', 'kind': 'theorem'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedKernelStateNormedSpace': {'module': 'JainFirst.Pairwise.NativeRetainedCompactTranslationKernel', 'kind': 'definition'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedZeroFactFour': {'module': 'JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery', 'kind': 'theorem'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedZeroStateNormedSpace': {'module': 'JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery', 'kind': 'definition'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_background_smooth': {'module': 'JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery', 'kind': 'theorem'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_autonomousGeometry': {'module': 'JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery', 'kind': 'definition'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedReadout_physicalReadout': {'module': 'JainFirst.Pairwise.NativeRetainedCompactCompletedZeroRecovery', 'kind': 'definition'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedAuxiliaryPhaseFactFour': {'module': 'JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase', 'kind': 'theorem'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedAuxiliaryPhaseStateNormedSpace': {'module': 'JainFirst.Pairwise.NativeRetainedCompactAuxiliaryPhase', 'kind': 'definition'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedIsolatedIndexFactFour': {'module': 'JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex', 'kind': 'theorem'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.retainedIsolatedIndexStateNormedSpace': {'module': 'JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex', 'kind': 'definition'},
        'JainFirst.Pairwise.NativeRelativeContinuationSection.exists_phase_zero_shift_neighborhood': {'module': 'JainFirst.Pairwise.NativeRetainedCompactIsolatedIndex', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexFactFour': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexJetFibreNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointIndexStateNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedPhysicalTranslation_cast': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.retainedPrescribedIndex_of_operator': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointIndex', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationPhysicalPhase.originalPrescribedPhaseFactFour': {'module': 'JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationPhysicalPhase.originalFunctional_of_physicalReadback': {'module': 'JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationPhysicalPhase.rotationAmbient_injective': {'module': 'JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationPhysicalPhase.prescribed_matrix_at_point': {'module': 'JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationPhysicalPhase.negative_prescribed_ambient_comparison': {'module': 'JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationPhysicalPhase.negative_prescribed_translation_readback': {'module': 'JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationPhysicalPhase.positive_prescribed_ambient_comparison': {'module': 'JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationPhysicalPhase.positive_prescribed_translation_readback': {'module': 'JainFirst.Pairwise.NativePrescribedEndpointOriginalPhase', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseFactFour': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseJetFibreNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseStateNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhase', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceFactFour': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice', 'kind': 'theorem'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceJetFibreNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.prescribedEndpointPhaseSliceStateNormedSpace': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice', 'kind': 'definition'},
        'JainFirst.Unconditional.ContinuationBreakingFrames.exists_inverse_on_originalPhase': {'module': 'JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOriginalPhaseSlice', 'kind': 'theorem'}}
    require(private == expected_private, 'Private contract escapes its reviewed origin')
    for owner in owners:
        require(source.count('public import ' + owner + '\n') == 1 and
                source.count('import all ' + owner + '\n') == 1, 'Missing public/import-all owner: ' + owner)
    return {'owners': owners, 'public': public, 'private': private, 'public_bodies': public_bodies,
            'private_bodies': private_bodies, 'structures': structures}

def verify(log_text, inv):
    rows = {tag: [] for tag in TAGS}
    for line in log_text.splitlines():
        if PREFIX not in line:
            continue
        tag, _, payload = line.split(PREFIX, 1)[1].partition(' ')
        require(tag in rows, 'Unknown audit marker: ' + tag)
        rows[tag].append(json.loads(payload))
    public = unique(rows['PUBLIC'], 'name')
    private = unique(rows['PRIVATE'], 'name')
    private_users = unique(rows['PRIVATE'], 'user_name')
    bodies = unique(rows['CONTRACT'], 'name')
    structures = unique(rows['STRUCTURE'], 'name')
    constructors = unique(rows['STRUCTURE_CTOR'], 'name')
    fields = unique(rows['STRUCTURE_FIELD'], 'name')
    axioms = unique(rows['AXIOMS'], 'name')
    origins = unique(rows['ORIGIN'], 'module')
    require(set(public) == set(inv['public']) and set(private_users) == set(inv['private']),
            'Public/private printed contracts differ from source inventory')
    require(set(structures) == set(inv['structures']) and set(origins) == set(inv['owners']) and
            len(rows['TOTAL']) == 1, 'Structure/origin/total inventory differs')
    expected_ctors = {n + '.mk' for n in inv['structures']}
    expected_fields = {n + '.' + f for n, r in inv['structures'].items() for f in r['fields']}
    require(set(constructors) == expected_ctors and set(fields) == expected_fields,
            'Constructor/direct projection inventory differs')
    structural = set(constructors) | set(fields)
    printed = set(public) | set(private) | structural
    require(printed <= set(axioms), 'Printed contract omitted from actual-origin traversal')
    expected_private_bodies = {private_users[n]['name'] for n in inv['private_bodies']}
    require(set(bodies) == set(inv['public_bodies']) | expected_private_bodies, 'Definition body inventory differs')
    kinds = {'definition', 'theorem', 'opaque', 'quotient', 'inductive', 'constructor', 'recursor'}
    flags = ['private', 'exported', 'required_public', 'required_private', 'required_structure_contract',
             'unsafe', 'partial', 'type_closed', 'stored_body_checked']
    for name, row in axioms.items():
        require(row['module'] in inv['owners'] and row['kind'] in kinds, 'Forbidden actual origin/kind: ' + name)
        require(all(type(row[f]) is bool for f in flags), 'Non-Boolean declaration flag: ' + name)
        require(not row['unsafe'] and not row['partial'] and row['type_closed'], 'Unsafe/partial/open declaration: ' + name)
        require(row['required_public'] == (name in public) and row['required_private'] == (name in private) and
                row['required_structure_contract'] == (name in structural), 'Contract flags disagree: ' + name)
        natural(row['type_fingerprint'], name + ' type')
        if row['stored_body_checked']:
            natural(row['body_fingerprint'], name + ' body')
        else:
            require(row['body_fingerprint'] is None, 'Absent body has a fingerprint: ' + name)
        if row['kind'] in {'definition', 'theorem', 'opaque'}:
            require(row['stored_body_checked'], 'Required stored body was not checked: ' + name)
        require(isinstance(row['axioms'], list) and len(row['axioms']) == len(set(row['axioms'])) and
                set(row['axioms']) <= ALLOWED, 'Unexpected or repeated recursive axiom: ' + name)

    def check_type(name, row, owner, kind, is_public):
        ax = axioms[name]
        require(row['module'] == ax['module'] == owner and row['kind'] == ax['kind'] == kind and
                row['type_fingerprint'] == ax['type_fingerprint'], 'Type/origin/kind disagreement: ' + name)
        if is_public:
            require(ax['exported'] and not ax['private'], 'Required public contract is not exported: ' + name)
        return rendered(row, 'type', name)

    full_public, full_private, full_ctors, full_fields, full_bodies = [], [], [], [], []
    for name, expected in inv['public'].items():
        full_public.append(check_type(name, public[name], expected['module'], expected['kind'], True))
    for user, expected in inv['private'].items():
        row = private_users[user]
        name = row['name']
        require(axioms[name]['private'] and name.startswith('_private.') and name.endswith('.' + user),
                'Private actual/user name binding differs: ' + user)
        full_private.append(check_type(name, row, expected['module'], expected['kind'], False))
    for name, row in bodies.items():
        ax = axioms[name]
        require(row['module'] == ax['module'] and ax['kind'] == 'definition' and
                type(row['private']) is bool and row['private'] == ax['private'] and
                row['body_fingerprint'] == ax['body_fingerprint'], 'Definition body binding differs: ' + name)
        if name in expected_private_bodies:
            require(row.get('user_name') in inv['private_bodies'] and
                    private_users[row['user_name']]['name'] == name, 'Private body user-name binding differs')
        else:
            require('user_name' not in row and not row['private'], 'Unexpected private public-definition body')
        full_bodies.append(rendered(row, 'body', name))

    flattened = {}
    for name, expected in inv['structures'].items():
        row = structures[name]
        require(row['module'] == expected['module'] and row['constructor'] == name + '.mk' and
                row['direct_fields'] == expected['fields'], 'Structure identity/direct fields differ: ' + name)
        ctor = constructors[name + '.mk']
        require(ctor['structure'] == name and natural(ctor['field_count'], name + ' field count') == len(expected['fields']),
                'Constructor fields differ: ' + name)
        natural(ctor['parameter_count'], name + ' parameter count')
        full_ctors.append(check_type(ctor['name'], ctor, expected['module'], 'constructor', True))
        parent_fields, flattened_names = {}, []
        for field_name in expected['fields']:
            projection = name + '.' + field_name
            field = fields[projection]
            require(field['structure'] == name and field['field'] == field_name,
                    'Direct field binding differs: ' + projection)
            subobject = field['subobject']
            flattened_names.append(field_name)
            if subobject is not None:
                require(subobject in expected['parents'] and subobject not in parent_fields,
                        'Unexpected or repeated embedded parent: ' + projection)
                parent_fields[subobject] = projection
                require(subobject in flattened, 'Parent structure is not earlier in reviewed inventory')
                flattened_names.extend(flattened[subobject])
            full_fields.append(check_type(projection, field, expected['module'], 'definition', True))
        expected_parent_rows = [{'structure': parent, 'projection': parent_fields[parent], 'subobject': True}
                                for parent in expected['parents']]
        require(set(parent_fields) == set(expected['parents']) and row['parents'] == expected_parent_rows,
                'Structure parent metadata differs: ' + name)
        require(row['flattened_fields_with_subobjects'] == flattened_names,
                'Flattened structure fields differ: ' + name)
        flattened[name] = flattened_names

    def counts(owner_set):
        selected = [r for r in axioms.values() if r['module'] in owner_set]
        pub = [r for r in inv['public'].values() if r['module'] in owner_set]
        priv = [r for r in inv['private'].values() if r['module'] in owner_set]
        return {'declarations': len(selected), 'private': sum(r['private'] for r in selected),
            'exported': sum(r['exported'] for r in selected), 'required_public': len(pub), 'required_private': len(priv),
            'required_theorems': sum(r['kind'] == 'theorem' for r in pub),
            'required_definitions': sum(r['kind'] == 'definition' for r in pub),
            'required_structures': sum(r['kind'] == 'inductive' for r in pub),
            'public_definition_bodies': sum(bodies[n]['module'] in owner_set for n in inv['public_bodies']),
            'private_definition_bodies': sum(bodies[n]['module'] in owner_set for n in expected_private_bodies),
            'structure_contracts': sum(axioms[n]['module'] in owner_set for n in structural),
            'stored_bodies_checked': sum(r['stored_body_checked'] for r in selected),
            'distinct_axioms': set().union(*(set(r['axioms']) for r in selected))}

    def summary(row, wanted, context):
        for key, value in wanted.items():
            if key == 'distinct_axioms':
                require(isinstance(row[key], list) and len(row[key]) == len(set(row[key])) and set(row[key]) == value,
                        'Axiom summary differs: ' + context)
            else:
                require(natural(row[key], context + '/' + key) == value, 'Count summary differs: ' + context + '/' + key)
    rule_count = 0
    for owner, row in origins.items():
        summary(row, counts({owner}), owner)
        rules = natural(row['recursor_rules_checked'], owner + '/recursor rules')
        if not any(r['module'] == owner and r['kind'] == 'recursor' for r in axioms.values()):
            require(rules == 0, 'Recursor rules counted without an owned recursor')
        rule_count += rules
    total = rows['TOTAL'][0]
    wanted = counts(set(inv['owners']))
    del wanted['structure_contracts']
    wanted.update({'modules': len(inv['owners']), 'structure_constructors': len(constructors),
                   'direct_structure_fields': len(fields), 'recursor_rules_checked': rule_count})
    summary(total, wanted, 'TOTAL')
    require(isinstance(total['allowed_axioms'], list) and len(total['allowed_axioms']) == len(ALLOWED) and
            set(total['allowed_axioms']) == ALLOWED, 'Allowed axiom set differs')
    return {'status': 'PASS-audit-record-consistency', 'rows': {k: len(v) for k, v in rows.items()},
        'total': total, 'origins': list(origins.values()), 'actual_declaration_kinds': dict(Counter(r['kind'] for r in axioms.values())),
        'full_public_types': full_public, 'full_private_types': full_private, 'full_definition_bodies': full_bodies,
        'full_constructor_types': full_ctors, 'full_field_types': full_fields, 'structure_metadata': list(structures.values()),
        'actual_origin_declarations': list(axioms.values()),
        'generated_counts': 'Derived from actual-origin AXIOMS rows; no generated declaration count is assumed.',
        'recursor_rule_counts': 'Original audit counters are checked for nonnegative values and summed across origins; individual rule RHS expressions are checked inside the source audit and are not reprinted in this record format.',
        'qualification': 'Audit text consistency only. Fresh compiler receipt/source/producer binding and independent mathematical type/body review remain separate requirements. No Lean/Lake/compiler/cache action was run.'}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit-source', required=True, type=Path)
    parser.add_argument('--log', required=True, type=Path)
    args = parser.parse_args()
    source = args.audit_source.read_bytes()
    log = args.log.read_bytes()
    report = verify(log.decode(), inventory(source.decode()))
    report.update({'audit_source_sha256': sha(source), 'audit_log_sha256': sha(log),
                   'audit_log_bytes': len(log)})
    print(json.dumps(report, indent=2, sort_keys=True))

if __name__ == '__main__':
    main()
