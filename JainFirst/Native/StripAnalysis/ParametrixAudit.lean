module

import JainFirst.Native.StripAnalysis.FibreCutoff
import JainFirst.Native.StripAnalysis.TransverseModel
import JainFirst.Native.StripAnalysis.ModelPatch
import JainFirst.Native.StripAnalysis.CompactDefect
import JainFirst.Native.StripAnalysis.CompactCorePatch
import JainFirst.Native.StripAnalysis.FrameAtlas
import JainFirst.Native.StripAnalysis.CoreEnds
import JainFirst.Native.StripAnalysis.CoreFrame
import JainFirst.Native.StripAnalysis.ConstantCoreFrames
import JainFirst.Native.StripAnalysis.ConstantPrincipalFredholm
import JainFirst.Native.StripAnalysis.TailFrame
import JainFirst.Native.StripAnalysis.GeometricTailFrame
import JainFirst.Native.StripAnalysis.FrameTransport
import JainFirst.Native.StripAnalysis.BlockSpecialization
import JainFirst.Native.StripAnalysis.TwoEndDecay
import JainFirst.Native.StripAnalysis.CompactPerturbation

/-!
# Axiom audit for the arbitrary-fibre core and end parametrix
-/

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripFibreMap_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripFibreMap_cutoff

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripFibreMap_cutoffClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripFibreMap_cutoffClosed

/--
info: 'JainFirst.Native.StripAnalysis.StripTransverseModel.exists_smallWeight_isInvertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.StripTransverseModel.exists_smallWeight_isInvertible

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripJetOperator_parametrix_of_transverseModelPatches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripJetOperator_parametrix_of_transverseModelPatches

/--
info: 'JainFirst.Native.StripAnalysis.StripTransverseModel.exists_uniform_smallWeight_isInvertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.StripTransverseModel.exists_uniform_smallWeight_isInvertible

/--
info: 'JainFirst.Native.StripAnalysis.exists_smallWeight_isFredholm_stripJetOperator_of_transverseModelPatches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_smallWeight_isFredholm_stripJetOperator_of_transverseModelPatches

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripTransverseModelPatch_of_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripTransverseModelPatch_of_cutoff

/--
info: 'JainFirst.Native.StripAnalysis.memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.memLp_and_expDecay_stripFibreCRCorrection_of_compactSupport

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripTransverseModelPatch_of_compactCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripTransverseModelPatch_of_compactCore

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripTransverseModelPatches_of_localFrames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripTransverseModelPatches_of_localFrames

/--
info: 'JainFirst.Native.StripAnalysis.exists_smallWeight_isFredholm_stripJetOperator_of_localFrames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_smallWeight_isFredholm_stripJetOperator_of_localFrames

/--
info: 'JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_localFrames_at_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_localFrames_at_weight

/--
info: 'JainFirst.Native.StripAnalysis.exists_smallWeight_isFredholm_stripJetOperator_of_core_and_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_smallWeight_isFredholm_stripJetOperator_of_core_and_ends

/--
info: 'JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_core_and_ends_at_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_core_and_ends_at_weight

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripTransverseLocalFrame_of_coreRegion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripTransverseLocalFrame_of_coreRegion

/--
info: 'JainFirst.Native.StripAnalysis.exists_constPrincipal_interior_coreFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_constPrincipal_interior_coreFrame

/--
info: 'JainFirst.Native.StripAnalysis.exists_constPrincipal_boundary_coreFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_constPrincipal_boundary_coreFrame

/--
info: 'JainFirst.Native.StripAnalysis.exists_constPrincipal_boundary_coreFrame_of_spanning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_constPrincipal_boundary_coreFrame_of_spanning

/--
info: 'JainFirst.Native.StripAnalysis.exists_smallWeight_isFredholm_stripJetOperator_of_constPrincipal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_smallWeight_isFredholm_stripJetOperator_of_constPrincipal

/--
info: 'JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_constPrincipal_at_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.isFredholm_stripJetOperator_of_constPrincipal_at_weight

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripTransverseLocalFrame_of_principal_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripTransverseLocalFrame_of_principal_decay

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripEndChart_coefficientDecay_of_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_stripEndChart_coefficientDecay_of_C1

/--
info: 'JainFirst.Native.StripAnalysis.exists_geometric_stripEndFrame_on_region' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_geometric_stripEndFrame_on_region

/--
info: 'JainFirst.Native.StripAnalysis.StripTransverseLocalFrame.exists_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.StripTransverseLocalFrame.exists_transport

/--
info: 'JainFirst.Native.Slice.Block.stripJetOperator_eq_blockStripJetOperator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripJetOperator_eq_blockStripJetOperator

/--
info: 'JainFirst.Native.Slice.Block.BlockStripLocalCornerFrame.toTransverseLocalFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.BlockStripLocalCornerFrame.toTransverseLocalFrame

/--
info: 'JainFirst.Native.StripAnalysis.exists_global_strip_expDecay_of_tailBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.exists_global_strip_expDecay_of_tailBounds

/--
info: 'JainFirst.Native.StripAnalysis.isCompactOperator_stripJetOperator_sub_of_exp_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.isCompactOperator_stripJetOperator_sub_of_exp_decay

/--
info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_exp_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_exp_decay
