module

public import JainFirst.Unconditional.Gluing.StripTranslationContinuity
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence
public import JainFirst.Unconditional.Gluing.LyapunovSchmidt
public import JainFirst.Unconditional.Gluing.GluingReduction
public import JainFirst.Unconditional.Gluing.SliceCoverage
public import JainFirst.Unconditional.Gluing.KernelFrame
public import JainFirst.Unconditional.Gluing.GluedConvergence
public import JainFirst.Unconditional.Gluing.GeometricSlice
public import JainFirst.Unconditional.Gluing.M1Reduction
public import JainFirst.Unconditional.Gluing.AdmissibleCollars
public import JainFirst.Unconditional.Gluing.GluedTubeConvergence

/-!
# Axiom audit for the gate4b session (strong parametric Newton, strip translations,
Lyapunov–Schmidt, topological coverage, `GluingAtFace` reduction)
-/

/--
info: 'JainFirst.Unconditional.Gluing.continuous_apply_of_strong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.continuous_apply_of_strong

/--
info: 'JainFirst.Unconditional.Gluing.exists_continuous_sliceZero_of_strong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.exists_continuous_sliceZero_of_strong

/--
info: 'JainFirst.Unconditional.Gluing.ring_inverse_comp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.ring_inverse_comp_spec

/--
info: 'JainFirst.Unconditional.Gluing.norm_neumannRightInverse_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.norm_neumannRightInverse_le

/--
info: 'JainFirst.Unconditional.Gluing.continuous_neumannRightInverse_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.continuous_neumannRightInverse_apply

/--
info: 'JainFirst.Unconditional.Gluing.exists_continuous_sliceZero_of_splice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.exists_continuous_sliceZero_of_splice

/--
info: 'JainFirst.Unconditional.Gluing.tendsto_nativeStripTranslateLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.tendsto_nativeStripTranslateLp

/--
info: 'JainFirst.Unconditional.Gluing.continuous_nativeStripTranslateLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.continuous_nativeStripTranslateLp

/--
info: 'JainFirst.Unconditional.Gluing.continuous_val_translateStripSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.continuous_val_translateStripSource

/--
info: 'JainFirst.Unconditional.Gluing.continuous_conjugate_translate_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.continuous_conjugate_translate_apply

/--
info: 'JainFirst.Unconditional.Gluing.norm_conjugate_translate_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.norm_conjugate_translate_apply_le

/--
info: 'JainFirst.Unconditional.Gluing.exists_unique_zero_in_slice_of_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.exists_unique_zero_in_slice_of_lipschitz

/--
info: 'JainFirst.Unconditional.Gluing.exists_lyapunovSchmidt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.exists_lyapunovSchmidt

/--
info: 'JainFirst.Unconditional.Gluing.isPreconnected_lyapunovSchmidt_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.isPreconnected_lyapunovSchmidt_graph

/--
info: 'JainFirst.Unconditional.Gluing.mem_lyapunovSchmidt_graph_of_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.mem_lyapunovSchmidt_graph_of_zero

/--
info: 'JainFirst.Unconditional.Gluing.closure_image_Ioi_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.closure_image_Ioi_subset

/--
info: 'JainFirst.Unconditional.Gluing.cover_of_preconnected_neighbourhoods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.cover_of_preconnected_neighbourhoods

/--
info: 'JainFirst.Unconditional.Gluing.parametrizedConverges_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.parametrizedConverges_comp

/--
info: 'JainFirst.Unconditional.Gluing.fullConverges_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.fullConverges_comp

/--
info: 'JainFirst.Unconditional.Gluing.nativeConv_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.nativeConv_comp

/--
info: 'JainFirst.Unconditional.Gluing.gluingAtFace_of_neighbourhoods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.gluingAtFace_of_neighbourhoods

/--
info: 'JainFirst.Unconditional.Gluing.sliceRightInverse_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.sliceRightInverse_spec

/--
info: 'JainFirst.Unconditional.Gluing.eq_of_ker_of_finrank_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.eq_of_ker_of_finrank_two

/--
info: 'JainFirst.Unconditional.Gluing.stripCover_of_sliceCloseness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.stripCover_of_sliceCloseness

/--
info: 'JainFirst.Unconditional.Gluing.kernelFrame_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.kernelFrame_spec

/--
info: 'JainFirst.Unconditional.Gluing.norm_slice_kernelProjection_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.norm_slice_kernelProjection_sub_le

/--
info: 'JainFirst.Unconditional.Gluing.norm_kernelProjection_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.norm_kernelProjection_le

/--
info: 'JainFirst.Unconditional.Gluing.norm_kernelFrame_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.norm_kernelFrame_mul_le

/--
info: 'JainFirst.Unconditional.Gluing.stripBrokenConverges_of_dist_preglue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.stripBrokenConverges_of_dist_preglue

/--
info: 'JainFirst.Unconditional.Gluing.TendstoUniformlyOn.comp_tendsto_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.TendstoUniformlyOn.comp_tendsto_index

/--
info: 'JainFirst.Unconditional.Gluing.SliceTestField.norm_pairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.SliceTestField.norm_pairing_le

/--
info: 'JainFirst.Unconditional.Gluing.geometricSlice_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.geometricSlice_apply

/--
info: 'JainFirst.Unconditional.Gluing.geometricSlice_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.geometricSlice_eq_zero_iff

/--
info: 'JainFirst.Unconditional.Gluing.norm_geometricSlice_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.norm_geometricSlice_le

/--
info: 'JainFirst.Unconditional.Gluing.stripTranslation_of_eqOn_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.stripTranslation_of_eqOn_shift

/--
info: 'JainFirst.Unconditional.Gluing.moduliCover_of_stripCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.moduliCover_of_stripCover

/--
info: 'JainFirst.Unconditional.Gluing.gluingAtFace_of_stripGluing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.gluingAtFace_of_stripGluing

/--
info: 'JainFirst.Unconditional.Gluing.seqCompact_of_admissibleExtraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.seqCompact_of_admissibleExtraction

/--
info: 'JainFirst.Unconditional.Gluing.gate4Accepted_of_collars_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.gate4Accepted_of_collars_admissible

/--
info: 'JainFirst.Unconditional.Gluing.dist_stripMap_tube_map_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.dist_stripMap_tube_map_le

/--
info: 'JainFirst.Unconditional.Gluing.stripBrokenConverges_of_tube_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Gluing.stripBrokenConverges_of_tube_values
