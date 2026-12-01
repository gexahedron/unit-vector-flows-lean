module

public import JainFirst.Unconditional.ProductModel.Parity.GramSign
public import JainFirst.Unconditional.ProductModel.Parity.ChordDegree
public import JainFirst.Unconditional.ProductModel.Parity.ChartFlow

/-!
# Axiom audit for the Hessian-bridge parts of nodes `minimum-parity` and `edge-tuple-parity` (incomplete)
-/

/--
info: 'JainFirst.Unconditional.ProductModel.Parity.det_toMatrix₂_eq_sq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.ProductModel.Parity.det_toMatrix₂_eq_sq_mul

/--
info: 'JainFirst.Unconditional.ProductModel.Parity.det_toMatrix₂_pos_iff_even_sigNeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.ProductModel.Parity.det_toMatrix₂_pos_iff_even_sigNeg

/--
info: 'JainFirst.Unconditional.ProductModel.Parity.roundGraphHeightChordGeometricDegree_eq_graphChordGeometricDegree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.ProductModel.Parity.roundGraphHeightChordGeometricDegree_eq_graphChordGeometricDegree

/--
info: 'JainFirst.Unconditional.ProductModel.Parity.mvfderiv_trivializationAt_mvfderiv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.ProductModel.Parity.mvfderiv_trivializationAt_mvfderiv_eq

/--
info: 'JainFirst.Unconditional.ProductModel.Parity.hasMFDerivAt_scaledDifferential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.ProductModel.Parity.hasMFDerivAt_scaledDifferential

/--
info: 'JainFirst.Unconditional.ProductModel.Parity.chordVectorField_contMDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.ProductModel.Parity.chordVectorField_contMDiff

/--
info: 'JainFirst.Unconditional.ProductModel.Parity.eventually_chordFlow_emb_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.ProductModel.Parity.eventually_chordFlow_emb_eq
