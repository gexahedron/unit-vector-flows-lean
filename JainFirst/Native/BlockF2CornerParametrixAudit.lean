module

public import JainFirst.Native.BlockF2FiniteParametrix
public import JainFirst.Native.BlockF2CornerParametrix
public import JainFirst.Native.BlockF2PrincipalStraightening
public import JainFirst.Native.BlockF2EndDefectBounds
public import JainFirst.Native.BlockF2ScalarPartition
public import JainFirst.Native.BlockF2PairedBoundaryFrame

/-!
# Axiom audit for the finite native corner parametrix

The native corner inverses and the explicit localized frame defects give a
two-sided parametrix once the finite frame maps form the pointwise partition.
-/

/--
info: 'JainFirst.Native.Slice.Block.finiteStripParametrix_compact_defects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.finiteStripParametrix_compact_defects

/--
info: 'JainFirst.Native.Slice.Block.exists_blockStripJetOperator_parametrix_of_cornerPatches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_blockStripJetOperator_parametrix_of_cornerPatches

/--
info: 'JainFirst.Native.Slice.Block.exists_smallWeight_isFredholm_blockStripJetOperator_of_cornerPatches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_smallWeight_isFredholm_blockStripJetOperator_of_cornerPatches

/--
info: 'JainFirst.Native.Slice.Block.exists_local_stripPrincipalStraightener' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_local_stripPrincipalStraightener

/--
info: 'JainFirst.Native.Slice.Block.norm_stripFibreCRCorrection_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.norm_stripFibreCRCorrection_le

/--
info: 'JainFirst.Native.Slice.Block.memLp_and_expDecay_stripFibreCRCorrection_of_endBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.memLp_and_expDecay_stripFibreCRCorrection_of_endBounds

/--
info: 'JainFirst.Native.Slice.Block.exists_finite_compactCore_cutoffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_finite_compactCore_cutoffs

/--
info: 'JainFirst.Native.Slice.Block.exists_normalized_strip_cutoffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.exists_normalized_strip_cutoffs

/--
info: 'JainFirst.Native.Slice.Block.stripPairedBoundaryFrame_intertwines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripPairedBoundaryFrame_intertwines

/--
info: 'JainFirst.Native.Slice.Block.stripPairedBoundaryFrame_map_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripPairedBoundaryFrame_map_span

/--
info: 'JainFirst.Native.Slice.Block.contDiffOn_stripPairedBoundaryFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.contDiffOn_stripPairedBoundaryFrame

