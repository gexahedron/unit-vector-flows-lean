module

import JainFirst.Native.BlockF2FibreCutoff
import JainFirst.Native.BlockF2CompactCorePatch
import JainFirst.Native.BlockF2LocalBoundaryFrames
import JainFirst.Native.BlockF2EndFrameInterpolation
import JainFirst.Native.BlockF2LagrangianPairedBasis
import JainFirst.Native.BlockF2TailCutoff
import JainFirst.Native.BlockF2CutoffDerivativeDecay
import JainFirst.Native.BlockF2EndCornerPatch
import JainFirst.Native.BlockF2PairedFrameBounds
import JainFirst.Native.BlockF2LocalStripCornerFrame
import JainFirst.Native.BlockF2NormalizedCutoffBounds
import JainFirst.Native.BlockF2WithinCutoff
import JainFirst.Native.BlockF2TwoTailCover
import JainFirst.Native.BlockF2FrameAtlasFredholm
import JainFirst.Native.BlockF2CoreEndsFredholm
import JainFirst.Native.BlockF2ActualEndCoefficients
import JainFirst.Native.BlockF2NormalizedEndCoefficients
import JainFirst.Native.BlockF2PairedPrincipalFrame

/-!
# Axiom audit for the exact closed-strip localization
-/

/--
info: 'JainFirst.Native.Slice.Block.BlockStripFibreMap.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.BlockStripFibreMap.cutoff

/--
info: 'JainFirst.Native.Slice.Block.memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport

/--
info: 'JainFirst.Native.Slice.Block.exists_blockStripCornerPatch_of_compactCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_blockStripCornerPatch_of_compactCore

/--
info: 'JainFirst.Native.Slice.Block.exists_local_stripPairedBoundaryFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_local_stripPairedBoundaryFrame

/--
info: 'JainFirst.Native.Slice.Block.stripEndFrameInterpolate_smoothInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripEndFrameInterpolate_smoothInverse

/--
info: 'JainFirst.Native.Slice.Block.exists_lagrangian_paired_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_lagrangian_paired_basis

/--
info: 'JainFirst.Native.Slice.Block.exists_lagrangian_fibreEquiv_intertwining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_lagrangian_fibreEquiv_intertwining

/--
info: 'JainFirst.Native.Slice.Block.exists_expDecay_fderiv_stripTailCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_expDecay_fderiv_stripTailCutoff

/--
info: 'JainFirst.Native.Slice.Block.exists_expDecay_fderiv_of_constant_strip_tails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_expDecay_fderiv_of_constant_strip_tails

/--
info: 'JainFirst.Native.Slice.Block.exists_blockStripCornerPatch_of_endFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_blockStripCornerPatch_of_endFrame

/--
info: 'JainFirst.Native.Slice.Block.exists_blockStripCornerPatch_of_endCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_blockStripCornerPatch_of_endCutoff

/--
info: 'JainFirst.Native.Slice.Block.norm_stripPairedBoundaryFrame_sub_id_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.norm_stripPairedBoundaryFrame_sub_id_le

/--
info: 'JainFirst.Native.Slice.Block.norm_fderiv_stripPairedBoundaryFrame_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.norm_fderiv_stripPairedBoundaryFrame_le

/--
info: 'JainFirst.Native.Slice.Block.exists_local_principal_and_boundary_straightening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_local_principal_and_boundary_straightening

/--
info: 'JainFirst.Native.Slice.Block.exists_normalized_strip_cutoffs_with_derivative_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_normalized_strip_cutoffs_with_derivative_decay

/--
info: 'JainFirst.Native.Slice.Block.exists_blockStripFibreMap_cutoffClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_blockStripFibreMap_cutoffClosed

/--
info: 'JainFirst.Native.Slice.Block.exists_compactCore_and_twoTail_strip_cutoffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_compactCore_and_twoTail_strip_cutoffs

/--
info: 'JainFirst.Native.Slice.Block.exists_smallWeight_isFredholm_blockStripJetOperator_of_localFrames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_smallWeight_isFredholm_blockStripJetOperator_of_localFrames

/--
info: 'JainFirst.Native.Slice.Block.exists_smallWeight_isFredholm_blockStripJetOperator_of_core_and_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_smallWeight_isFredholm_blockStripJetOperator_of_core_and_ends

/--
info: 'JainFirst.Native.Slice.Block.exists_stripChart_coefficients_decay_of_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_stripChart_coefficients_decay_of_C1

/--
info: 'JainFirst.Native.Slice.Block.blockEndChart_structure_center' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.blockEndChart_structure_center

/--
info: 'JainFirst.Native.Slice.Block.exists_normalized_blockEndChart_coefficientDecay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_normalized_blockEndChart_coefficientDecay

/--
info: 'JainFirst.Native.Slice.Block.stripPairedBoundaryFrame_eq_id_add_variation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripPairedBoundaryFrame_eq_id_add_variation

/--
info: 'JainFirst.Native.Slice.Block.stripPairedPrincipalFrame_intertwines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripPairedPrincipalFrame_intertwines

/--
info: 'JainFirst.Native.Slice.Block.stripPairedPrincipalFrame_map_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripPairedPrincipalFrame_map_bottom

/--
info: 'JainFirst.Native.Slice.Block.stripPairedPrincipalFrame_map_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripPairedPrincipalFrame_map_top

