module

public import JainFirst.Native.BlockF2CompactPerturbation

/-!
# Axiom checks for compact perturbations on the native strip carrier

The reference Fredholm operator and principal inverse remain separate inputs.
-/

/--
info: 'JainFirst.Native.Slice.Block.stripUnweightedJetL_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.stripUnweightedJetL_ae

/--
info: 'JainFirst.Native.Slice.Block.isCompactOperator_stripGrowingValue_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.isCompactOperator_stripGrowingValue_window

/--
info: 'JainFirst.Native.Slice.Block.isCompactOperator_stripGrowingValue_mul_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.isCompactOperator_stripGrowingValue_mul_of_vanishing

/--
info: 'JainFirst.Native.Slice.Block.isCompactOperator_stripGrowingValue_mul_of_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.isCompactOperator_stripGrowingValue_mul_of_exp_decay

/--
info: 'JainFirst.Native.Slice.Block.isCompactOperator_blockStripJetOperator_sub_of_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.isCompactOperator_blockStripJetOperator_sub_of_exp_decay

/--
info: 'JainFirst.Native.Slice.Block.fredholm_index_blockStripJetOperator_of_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.fredholm_index_blockStripJetOperator_of_exp_decay
