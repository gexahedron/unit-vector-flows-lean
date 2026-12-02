module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Interface
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.UnitaryNormalForm
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.PairingSign
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.EndChord
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.Brane
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.Degree
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.BaseModel
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.BaseInterval
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.StripParity
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.CapParity
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.CapDegree

/-!
# Axiom audit for node `cap-degree` (package C)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11e–§11g. Every exported theorem of package C depends
only on `propext`, `Classical.choice`, `Quot.sound`. Updated as package C grows.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_unitaryNormalForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_unitaryNormalForm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_linearEquiv_euclidean_of_hermitian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_linearEquiv_euclidean_of_hermitian

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.hermForm_conj_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.hermForm_conj_symm

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.hermForm_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.hermForm_smul_left

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndChord_spec_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndChord_spec_ext

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndChord_endPaths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndChord_endPaths

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndModel_invertible_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndModel_invertible_interval

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndModel_C_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedEndModel_C_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_inputBraneCompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_inputBraneCompatible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_outputBraneCompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_outputBraneCompatible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedInputCapOperator_eq_inCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedInputCapOperator_eq_inCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCapOperator_eq_outCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCapOperator_eq_outCap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_segmentPairing_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_segmentPairing_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairingDet_pos_iff_of_tames' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairingDet_pos_iff_of_tames

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.basisFrame_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.basisFrame_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.range_basisFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.range_basisFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.orientedIntersectionDegree_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.orientedIntersectionDegree_congr

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_congr

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.symplecticBoundaryPairingMatrix_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.symplecticBoundaryPairingMatrix_transport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairingDet_pos_iff_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairingDet_pos_iff_of_equiv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.FloerGeometry_degree_eq_of_heq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.FloerGeometry_degree_eq_of_heq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.roundGraphRelativeChordGeometricDegree_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.roundGraphRelativeChordGeometricDegree_congr

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.roundGraphRelativeChordGeometricDegree_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.roundGraphRelativeChordGeometricDegree_of_isEmpty

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedGeometry_degree_eq_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedGeometry_degree_eq_relative

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.sup_eq_top_of_lagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.sup_eq_top_of_lagrangian

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedEnd_pairDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedEnd_pairDegree

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedInput_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedInput_degree_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutput_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutput_degree_eq

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.lagrangianFrameMap_I_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.lagrangianFrameMap_I_smul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.lagrangian_inf_map_J_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.lagrangian_inf_map_J_eq_bot

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.lagrangianFrameMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.lagrangianFrameMap_injective

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.mem_pi_realLine_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.mem_pi_realLine_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.mem_pi_angleLine_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.mem_pi_angleLine_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.lagrangianFrame_mem_map_J_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.lagrangianFrame_mem_map_J_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.lagrangianFrame_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.lagrangianFrame_mem_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairOperator_base_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairOperator_base_isInvertible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairOperator_base_isInvertible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairOperator_base_isInvertible_iff

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairOperator_base_isInvertible_iff_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairOperator_base_isInvertible_iff_base

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.standardBaseForm_compatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.standardBaseForm_compatible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.standardBaseReal_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.standardBaseReal_isLagrangian

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.standardBaseOperator_eq_pairOperator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.standardBaseOperator_eq_pairOperator

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedBase_invertible_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedBase_invertible_interval

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frame_clamp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frame_clamp

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.basisFrame_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.basisFrame_single

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frame_one_basisFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.capPath_frame_one_basisFrame

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_reindex

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_of_isEmpty

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.stripConstantPrincipal_index_of_subsingleton'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.stripConstantPrincipal_index_of_subsingleton'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.continuous_clampParameter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.continuous_clampParameter

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.clampParameter_stripParameter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.clampParameter_stripParameter

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.clampParameter_start' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.clampParameter_start

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.clampParameter_finish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.clampParameter_finish

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.denseRange_stripParameter'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.denseRange_stripParameter'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.isLagrangian_map_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.isLagrangian_map_transport

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_starProjection_capPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.contDiff_starProjection_capPath

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_false

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_true

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_pairing_basisFrame_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_pairing_basisFrame_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOperator_index_mod_two_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOperator_index_mod_two_fin

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOperator_index_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOperator_index_mod_two

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.concatFrame_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.concatFrame_of_nonpos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.concatFrame_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.concatFrame_of_nonneg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.disjoint_map_J_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.disjoint_map_J_self

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.exists_capPath_to_map_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.exists_capPath_to_map_J

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_capPathRefl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zPlanes_capPathRefl

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zOperator_capPathRefl_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zOperator_capPathRefl_isInvertible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.index_eq_zero_of_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.index_eq_zero_of_isInvertible

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.zmod_two_eq_one_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.zmod_two_eq_one_of_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.orientedIntersectionDegree_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.orientedIntersectionDegree_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.orientedIntersectionDegree_neg_one_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.orientedIntersectionDegree_neg_one_pow_mul

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_basisChange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_basisChange

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_change

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.det_pairing_J_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.det_pairing_J_pos

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_basePathIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_basePathIn

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.pairDegree_swap

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.orientation_map_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.orientation_map_neg

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inCap_basePathIn_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inCap_basePathIn_index

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inCap_basePathIn_index_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inCap_basePathIn_index_of_lt

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inCap_add_outCap_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inCap_add_outCap_index

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inCap_index_eq_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inCap_index_eq_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.inCap_index_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.inCap_index_mod_two

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outCap_index_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outCap_index_mod_two

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.outCap_index_mod_two'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.outCap_index_mod_two'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.card_dart_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.card_dart_zmod_two

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.finrank_selectedFibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.finrank_selectedFibre

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.finrank_selectedFibre'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.finrank_selectedFibre'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.orientation_map_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.orientation_map_of_isEmpty

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedInputCap_index_mod_two_of_gz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedInputCap_index_mod_two_of_gz

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCap_index_mod_two_of_gz'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCap_index_mod_two_of_gz'

/--
info: 'JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCap_index_mod_two_of_gz' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.Degree.selectedOutputCap_index_mod_two_of_gz
