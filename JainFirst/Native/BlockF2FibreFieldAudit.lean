module

public import JainFirst.Native.BlockF2FibreFieldBounds
public import JainFirst.Native.BlockF2FibreFieldEquiv
public import JainFirst.Native.BlockF2FibreFieldDefect
public import JainFirst.Native.BlockF2FibrePartition

/-!
# Axiom audit for variable fibre maps on the literal strip completion

The moving-frame transport acts in the actual weighted completion. The audited
defect formula gives a compact coefficient under the stated exponential bound.
-/

/--
info: 'JainFirst.Native.Slice.Block.stripFibreFieldTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripFibreFieldTransport

/--
info: 'JainFirst.Native.Slice.Block.stripFibreFieldTransport_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripFibreFieldTransport_ae

/--
info: 'JainFirst.Native.Slice.Block.memLp_top_stripFibreJetField_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.memLp_top_stripFibreJetField_of_bound

/--
info: 'JainFirst.Native.Slice.Block.stripFibreFieldEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripFibreFieldEquiv

/--
info: 'JainFirst.Native.Slice.Block.stripFibreTargetFieldEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripFibreTargetFieldEquiv

/--
info: 'JainFirst.Native.Slice.Block.blockStripJetOperator_fibreField_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.blockStripJetOperator_fibreField_defect

/--
info: 'JainFirst.Native.Slice.Block.isCompactOperator_blockStripJetOperator_fibreField_defect_of_exp_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.isCompactOperator_blockStripJetOperator_fibreField_defect_of_exp_decay

/--
info: 'JainFirst.Native.Slice.Block.stripFibrePartition_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripFibrePartition_source

/--
info: 'JainFirst.Native.Slice.Block.stripFibrePartition_target' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.Slice.Block.stripFibrePartition_target

