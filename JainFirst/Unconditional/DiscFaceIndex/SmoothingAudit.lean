module

public import JainFirst.Unconditional.DiscFaceIndex.Smoothing

/-!
# Audit of the smoothing index modules of the disc-face index

Enforced axiom guards (`#guard_msgs`) for every public theorem and definition of
`SmoothingTrineIndex.lean`, `SmoothingBaseIndex.lean`, `SmoothingSelectedIndex.lean`,
`SmoothingOrdinary.lean`, `SmoothingTrine.lean` and `Smoothing.lean`: only `propext`,
`Classical.choice`, `Quot.sound`.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.DiscFaceIndex

end JainFirst.Unconditional.DiscFaceIndex

/-! ### `SmoothingTrineIndex.lean` -/

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.TrineNativeIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.TrineNativeIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.sameEnd_energy_eq_pi_mul_index_of_relativeChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.sameEnd_energy_eq_pi_mul_index_of_relativeChain

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineSameEnd_classArea_eq_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineSameEnd_classArea_eq_energy

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineFace_classArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineFace_classArea

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineFace_nativeIndex_eq_two_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineFace_nativeIndex_eq_two_of_class

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineFace_nativeIndexTwo_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineFace_nativeIndexTwo_of_class

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineFace_nativeIndexTwo_of_originalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineFace_nativeIndexTwo_of_originalPacket

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineFace_class_add_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineFace_class_add_stationary

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineFace_nativeIndexTwo_of_closedClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineFace_nativeIndexTwo_of_closedClass

/-! ### `SmoothingBaseIndex.lean` -/

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.baseStage_stationary_index_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.baseStage_stationary_index_eq_zero

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.baseStage_index_sub_stationary_eq_maslov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.baseStage_index_sub_stationary_eq_maslov

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.baseStage_index_eq_two_of_lowerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.baseStage_index_eq_two_of_lowerClass

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.baseStage_index_eq_two_of_upperClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.baseStage_index_eq_two_of_upperClass

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.selectedSection_index_eq_linearization_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.selectedSection_index_eq_linearization_index

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.retainedIndex_eq_two_of_lowerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.retainedIndex_eq_two_of_lowerClass

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.retainedIndex_eq_two_of_upperClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.retainedIndex_eq_two_of_upperClass

/-! ### `SmoothingSelectedIndex.lean` -/

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.selectedWeightOrder_discFaceClass_indexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.selectedWeightOrder_discFaceClass_indexTwo

/-! ### `SmoothingOrdinary.lean` -/

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.IsOrdinaryDiscFaceSmoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.IsOrdinaryDiscFaceSmoothing

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.OrdinaryDiscFaceSmoothingIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.OrdinaryDiscFaceSmoothingIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.ordinarySmoothing_eventually_index_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.ordinarySmoothing_eventually_index_eq_two

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.ordinaryDiscFaceSmoothingIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.ordinaryDiscFaceSmoothingIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.OrdinaryDiscFaceSmoothingRetainedIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.OrdinaryDiscFaceSmoothingRetainedIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.BaseDiscFaceSmoothingIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.BaseDiscFaceSmoothingIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.ordinarySmoothing_eventually_retainedIndex_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.ordinarySmoothing_eventually_retainedIndex_eq_two

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.ordinaryDiscFaceSmoothingRetainedIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.ordinaryDiscFaceSmoothingRetainedIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.baseSmoothing_eventually_index_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.baseSmoothing_eventually_index_eq_two

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.baseDiscFaceSmoothingIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.baseDiscFaceSmoothingIndexTwo

/-! ### `SmoothingTrine.lean` -/

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.IsTrineDiscFaceSmoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.IsTrineDiscFaceSmoothing

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.TrineDiscFaceSmoothingIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.TrineDiscFaceSmoothingIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineSmoothing_eventually_nativeIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineSmoothing_eventually_nativeIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineDiscFaceSmoothingIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineDiscFaceSmoothingIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.trineDiscFaceSmoothingIndexTwo_of_originalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.trineDiscFaceSmoothingIndexTwo_of_originalPacket

/-! ### `Smoothing.lean` -/

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.selectedWeightOrder_discFaceSmoothing_indexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.selectedWeightOrder_discFaceSmoothing_indexTwo
