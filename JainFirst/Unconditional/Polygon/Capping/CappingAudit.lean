module

public import JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart
public import JainFirst.Unconditional.Polygon.Capping.CappingArithmetic
public import JainFirst.Unconditional.Polygon.Capping.CentreEndFrames
public import JainFirst.Unconditional.Polygon.Capping.EndModelDecay

/-!
# Axiom audit for the gate2-capping packages (shared native chart, exact zeros)
-/

/--
info: 'JainFirst.Unconditional.Polygon.Capping.exists_selectedLocalModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.exists_selectedLocalModel

/--
info: 'JainFirst.Unconditional.Polygon.Capping.exists_ambient_close' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.exists_ambient_close

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.exists_valueRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.exists_valueRadius

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.centre_nativeBodyRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.centre_nativeBodyRow

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.fixed_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.fixed_isFredholm

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.exists_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.exists_universal

/--
info: 'JainFirst.Unconditional.Polygon.Capping.exists_selectedNativeChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.exists_selectedNativeChart

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.toUniversalChart_exactZeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.toUniversalChart_exactZeros

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.toUniversalChart_centredAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.toUniversalChart_centredAt

/--
info: 'JainFirst.Unconditional.Polygon.Capping.selectedExactParityCharts_of_nativeParity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.selectedExactParityCharts_of_nativeParity

/--
info: 'JainFirst.Unconditional.Polygon.Capping.fixedIndex_parity_of_capping' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.fixedIndex_parity_of_capping

/--
info: 'JainFirst.Unconditional.Polygon.Capping.fixedIndex_parity_of_capping_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.fixedIndex_parity_of_capping_shift

/--
info: 'JainFirst.Unconditional.Polygon.Capping.card_dart_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.card_dart_even

/--
info: 'JainFirst.Unconditional.Polygon.Capping.card_dart_mul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.card_dart_mul_eq_zero

/--
info: 'JainFirst.Unconditional.Polygon.Capping.EndFrameData.endModelAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.EndFrameData.endModelAt

/--
info: 'JainFirst.Unconditional.Polygon.Capping.selectedEnd_endFrameData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.selectedEnd_endFrameData

/--
info: 'JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.centre_endFrameData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.centre_endFrameData

/--
info: 'JainFirst.Unconditional.Polygon.Capping.exists_invertible_geometric_halfStripTailModel_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.exists_invertible_geometric_halfStripTailModel_decay

/--
info: 'JainFirst.Unconditional.Polygon.Capping.exists_roundGraphPolygonEnd_invertibleTailModel_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Capping.exists_roundGraphPolygonEnd_invertibleTailModel_decay
