module

public import JainFirst.Unconditional.CylindricalEndBlocks.ChartIndex
public import JainFirst.Unconditional.CylindricalEndBlocks.SelfParity
public import JainFirst.Unconditional.CylindricalEndBlocks.FullIndex
public import JainFirst.Unconditional.CylindricalEndBlocks.Main
public import JainFirst.Unconditional.CylindricalEndBlocks.IsolatedBridge
public import JainFirst.Pairwise.NativeCylindricalIsolatedFinitenessAligned
public import JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
public import JainFirst.Pairwise.NativeCylindricalBrokenCharacters
public import JainFirst.Pairwise.NativeCylindricalRigidAligned
public import JainFirst.Pairwise.EdgeReplacement
public import JainFirst.Pairwise.GraphEndpoint

/-!
# Enforced axiom and joint-import audit for `CylindricalEndBlocks`

Verifies:
1. Joint-import compatibility with `NativeCylindricalSelectedAllStripRegularity`,
   `NativeCylindricalBrokenCharacters`, `NativeCylindricalRigidAligned`, `EdgeReplacement`,
   and `GraphEndpoint` (zero `local instance` / namespace collisions).
2. Enforced `#guard_msgs (whitespace := lax) in #print axioms ...` coverage of **100%** of
   public theorems (125/125) and key value-producing definitions across `Carriers`, `Characters`,
   `IndexSplit`, `ChartIndex`, `SelfParity`, `FullIndex`, `Main`, and `IsolatedBridge` — strictly
   within `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace JainFirst.Unconditional.CylindricalEndBlocks.Audit

open JainFirst.Unconditional.CylindricalEndBlocks

/-! ## Carriers.lean -/

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.chordTransport_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chordTransport_val

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.stripTransport_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripTransport_map

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.moduliTransport_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moduliTransport_mk

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.isolatedTransport_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isolatedTransport_val

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.stripEndpointTransport_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripEndpointTransport_map

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.moduliEndpointTransport_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moduliEndpointTransport_mk

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.isolatedEndpointTransport_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isolatedEndpointTransport_val

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.member_timeOneHomeomorph_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms member_timeOneHomeomorph_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.member_chordFinalLower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms member_chordFinalLower_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.memberFinalData_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memberFinalData_hamiltonian

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.endUpperSupport_eq_originalUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endUpperSupport_eq_originalUpper

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.member_endChords_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms member_endChords_finite

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingParameter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingParameter_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.finalFrameChordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finalFrameChordEquiv

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullChordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullChordEquiv

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFinalStripHomeomorph_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFinalStripHomeomorph_map

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFinalStripHomeomorph_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFinalStripHomeomorph_polygonClass

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFinalModuliHomeomorph_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFinalModuliHomeomorph_polygonClass

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFinalIsolatedHomeomorph_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFinalIsolatedHomeomorph_val

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullStripHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullStripHomeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullModuliHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullModuliHomeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullIsolatedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullIsolatedHomeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullIsolatedHomeomorph_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullIsolatedHomeomorph_val

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFull_isolated_finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFull_isolated_finite_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFinalChord_planar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFinalChord_planar

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullChord_planar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullChord_planar

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_crossings_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_crossings_ne

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingChordSumEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingChordSumEquiv

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_anti_to_torus_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_anti_to_torus_isEmpty

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_anti_to_torus_isolated_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_anti_to_torus_isolated_isEmpty

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFinalStripHomeomorph_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFinalStripHomeomorph_map

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFinalStripHomeomorph_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFinalStripHomeomorph_polygonClass

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFinalModuliHomeomorph_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFinalModuliHomeomorph_polygonClass

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFinalIsolatedHomeomorph_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFinalIsolatedHomeomorph_val

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullStripHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullStripHomeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullModuliHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullModuliHomeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullIsolatedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullIsolatedHomeomorph

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullIsolatedHomeomorph_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullIsolatedHomeomorph_val

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFull_isolated_finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFull_isolated_finite_iff

/-! ## Characters.lean -/

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.stripWeight_neg_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripWeight_neg_of_gauge

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.nativeTraceEndImageModuli_transport_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeTraceEndImageModuli_transport_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.fibreRestrictedEvaluation_lower_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fibreRestrictedEvaluation_lower_disc

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_torus_upper_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_torus_upper_disc

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_anti_upper_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_anti_upper_disc

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoing_upper_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_upper_disc

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedMovingEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingEvaluation

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedMovingExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingExponent

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedMovingWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingWeight

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullModuli_paperEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullModuli_paperEvaluation

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullModuli_paperEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullModuli_paperEvaluation

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.exists_outgoing_nativeTraceEnd_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_outgoing_nativeTraceEnd_gauge

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.exists_incoming_nativeTraceEnd_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_incoming_nativeTraceEnd_gauge

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.exists_incoming_torus_graph_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_incoming_torus_graph_gauge

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.exists_incoming_anti_graph_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_incoming_anti_graph_gauge

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingNativeTraceEndGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingNativeTraceEndGauge

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullModuli_weight_eq_nativeTraceEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullModuli_weight_eq_nativeTraceEnd

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingNativeTraceEndGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingNativeTraceEndGauge

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullModuli_weight_eq_nativeTraceEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullModuli_weight_eq_nativeTraceEnd

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingTorusGraphGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingTorusGraphGauge

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingTorus_weight_eq_stageExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingTorus_weight_eq_stageExponent

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingAntiGraphGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingAntiGraphGauge

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingAnti_weight_eq_stageExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingAnti_weight_eq_stageExponent

/-! ## IndexSplit.lean -/

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.index_stripJetOperator_of_fibreTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms index_stripJetOperator_of_fibreTransport

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingPlanarSlope_isFredholm_and_index_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingPlanarSlope_isFredholm_and_index_zero

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.binary_sameFibre_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_sameFibre_index_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.reassoc_blockIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reassoc_blockIndex_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.sameFibre_section_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sameFibre_section_index_eq

/-! ## ChartIndex.lean -/

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.transportChart_fderiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportChart_fderiv_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.transportChart_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transportChart_index_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.modelChangeChart_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms modelChangeChart_index_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.endFrameTransport_preserves_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endFrameTransport_preserves_index

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.fullFeatures_bound_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fullFeatures_bound_of_compact

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.zeroWeight_frame_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroWeight_frame_index_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.levelIndex_eq_zeroWeight_section_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms levelIndex_eq_zeroWeight_section_index

/-! ## SelfParity.lean -/

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.movedLower_range_eq_C₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms movedLower_range_eq_C₀

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_discMaslov_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_discMaslov_even

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_selfStrip_levelIndex_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_selfStrip_levelIndex_even

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_outgoing_indexOneQuotient_self_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_outgoing_indexOneQuotient_self_eq_empty

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_incoming_indexOneQuotient_self_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_incoming_indexOneQuotient_self_eq_empty

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_incoming_anti_to_torus_indexOneQuotient_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_incoming_anti_to_torus_indexOneQuotient_empty

/-! ## FullIndex.lean -/

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.compactOriginalUpper_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactOriginalUpper_eq_range

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.endCompactChord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endCompactChord

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.endCompactStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endCompactStrip

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.endCompactStrip_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endCompactStrip_map

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullStripHomeomorph_map_eq_insertMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullStripHomeomorph_map_eq_insertMap

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullStripHomeomorph_map_eq_insertMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullStripHomeomorph_map_eq_insertMap

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.CompactEndRoundIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactEndRoundIndex

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoing_compactEndRoundIndex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_compactEndRoundIndex_spec

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingEndRoundIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingEndRoundIndex

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingEndRoundIndex_isCompactRoundIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingEndRoundIndex_isCompactRoundIndex

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingEndRoundIndex_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingEndRoundIndex_unique

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoing_levelIndex_eq_endRoundIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_levelIndex_eq_endRoundIndex

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingEndIndexOneQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingEndIndexOneQuotient

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullStripHomeomorph_nonstationary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullStripHomeomorph_nonstationary_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullModuliHomeomorph_stripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullModuliHomeomorph_stripPoint

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingFullModuli_indexOneQuotient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingFullModuli_indexOneQuotient_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_compactEndRoundIndex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_compactEndRoundIndex_spec

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingEndRoundIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingEndRoundIndex

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingEndRoundIndex_isCompactRoundIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingEndRoundIndex_isCompactRoundIndex

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingEndRoundIndex_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingEndRoundIndex_unique

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_levelIndex_eq_endRoundIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_levelIndex_eq_endRoundIndex

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingEndIndexOneQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingEndIndexOneQuotient

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullStripHomeomorph_nonstationary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullStripHomeomorph_nonstationary_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullModuliHomeomorph_stripPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullModuliHomeomorph_stripPoint

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingFullModuli_indexOneQuotient_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingFullModuli_indexOneQuotient_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.exists_fredholm_product_companion_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_fredholm_product_companion_at

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingEndIndexOneQuotient_finite_of_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingEndIndexOneQuotient_finite_of_ambient

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingEndIndexOneQuotient_finite_of_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingEndIndexOneQuotient_finite_of_ambient

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.selectedStageRigidFinite_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedStageRigidFinite_all

/-! ## Main.lean -/

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.weightedDifferential_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedDifferential_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.stageCounts_differential_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stageCounts_differential_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.unitScaleEquiv_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unitScaleEquiv_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.unitScaleEquiv_symm_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unitScaleEquiv_symm_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.chordRelabelEquiv_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chordRelabelEquiv_apply

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.chordRelabelEquiv_apply_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chordRelabelEquiv_apply_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.weightedMatrix_congr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedMatrix_congr_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.weightedDifferential_congr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedDifferential_congr_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.weightedDifferential_congr_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedDifferential_congr_unit

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.square_zero_and_acyclic_iff_of_equiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_zero_and_acyclic_iff_of_equiv

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.triangular_of_sumEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangular_of_sumEquiv

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.triangular_prodMap_intertwine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangular_prodMap_intertwine

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoing_pred_paper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_pred_paper_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoing_pred_nativeTraceEnd_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_pred_nativeTraceEnd_iso

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_pred_triangular_paper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_pred_triangular_paper_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_pred_triangular_nativeTraceEnd_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_pred_triangular_nativeTraceEnd_iso

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_pred_triangular_stageExponent_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_pred_triangular_stageExponent_iso

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoing_ambient_isolated_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_ambient_isolated_finite

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_ambient_diag_isolated_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_ambient_diag_isolated_finite

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoing_isolated_block_identification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_isolated_block_identification

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.falseEndStageCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms falseEndStageCounts

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_isolated_triangular_stageCounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_isolated_triangular_stageCounts

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_isolated_diag_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_isolated_diag_blocks

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoing_indexOne_block_identification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoing_indexOne_block_identification

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incoming_indexOne_triangular_identification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_indexOne_triangular_identification

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_diagonal_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_diagonal_index_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_outgoing_diagonal_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_outgoing_diagonal_index_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_incoming_diagonal_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_incoming_diagonal_index_eq

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.selected_regular_endBlocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selected_regular_endBlocks

/-! ## IsolatedBridge.lean -/

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.weightedDifferential_subtype_eq_of_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weightedDifferential_subtype_eq_of_iff

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_outgoing_isolated_iff_indexOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_outgoing_isolated_iff_indexOne

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_incoming_isolated_iff_indexOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_incoming_isolated_iff_indexOne

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_outgoing_isolated_self_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_outgoing_isolated_self_isEmpty

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.retainedData_incoming_isolated_self_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedData_incoming_isolated_self_isEmpty

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingEnd_isolated_iff_endIndexOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingEnd_isolated_iff_endIndexOne

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingEnd_isolated_iff_endIndexOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingEnd_isolated_iff_endIndexOne

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.outgoingEnd_isolated_self_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outgoingEnd_isolated_self_isEmpty

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.incomingEnd_isolated_self_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incomingEnd_isolated_self_isEmpty

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.selectedStageIsolatedFinite_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selectedStageIsolatedFinite_all

/-- info: 'JainFirst.Unconditional.CylindricalEndBlocks.selected_regular_endBlocks_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms selected_regular_endBlocks_isolated

end JainFirst.Unconditional.CylindricalEndBlocks.Audit
