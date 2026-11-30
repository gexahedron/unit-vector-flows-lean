module

public import JainFirst.Simplified
import JainFirst.Unconditional.PSS.NarySplitCount
import JainFirst.SmallHamiltonianSupport
import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductFirstCount
import JainFirst.PaperFaithful.Pearl2.MiddleUnaryAssembly

/-! # Exact conditional target and axiom audit for the simplified proof -/

example : JainFirst.Simplified.WitnessConstruction → JainFirst.JainFirstConjecture :=
  JainFirst.Simplified.jainFirstConjecture_of_witnesses

section Detector

open JainFirst.Unconditional.PSS

-- The top chord can hit the index-two chord. The remaining even chord survives.
private noncomputable def topToTwo : Module.End (ZMod 2) (Fin 4 →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) (fun j : Fin 4 => if j = 3 then trineChord 2 else 0)

example : topToTwo (trineChord 0) = 0 ∧ topToTwo (trineChord 1) = 0 ∧
    topToTwo (trineChord 2) = 0 ∧ topToTwo (trineChord 3) = trineChord 2 := by
  simp [topToTwo, trineChord, Finsupp.linearCombination_single]

end Detector

/-- info: 'JainFirst.Floer.j0R5_finite_triangleProduct_classEvaluationFiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.j0R5_finite_triangleProduct_classEvaluationFiber

/-- info: 'JainFirst.Floer.j0R5_triangleEvaluationDegreesEqual_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.j0R5_triangleEvaluationDegreesEqual_product

/-- info: 'JainFirst.Simplified.trinePotential_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Simplified.trinePotential_eq_zero

/-- info: 'ChosenSquareWeights.inverse_triple_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChosenSquareWeights.inverse_triple_relation

/-- info: 'ChosenSquareWeights.sum_weights' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChosenSquareWeights.sum_weights

/-- info: 'ChosenSquareWeights.product_weights' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChosenSquareWeights.product_weights

/-- info: 'ChosenSquareWeights.weight_eq_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChosenSquareWeights.weight_eq_quotient

/-- info: 'ChosenSquareWeights.weight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChosenSquareWeights.weight_ne_zero

/-- info: 'JainFirst.isZero_relativeH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.isZero_relativeH1

/-- info: 'JainFirst.trineRelativeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.trineRelativeEvaluation

/-- info: 'JainFirst.chosenTrineUnits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.chosenTrineUnits_spec

/-- info: 'JainFirst.exists_squareTrineLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.exists_squareTrineLift

/-- info: 'JainFirst.Graph.finiteRoot_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Graph.finiteRoot_triple

/-- info: 'JainFirst.squareTrineBackground_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.squareTrineBackground_sphere

/-- info: 'JainFirst.Graph.exists_finite_weightFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Graph.exists_finite_weightFlow

/-- info: 'JainFirst.Graph.graphSquare_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Graph.graphSquare_vertex

/-- info: 'JainFirst.Graph.criticalRoots_graphSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Graph.criticalRoots_graphSquare

/-- info: 'JainFirst.jainFirst_of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.jainFirst_of_small

/-- info: 'JainFirst.Unconditional.PSS.sum_isolatedStrip_eq_sum_activeFactors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.sum_isolatedStrip_eq_sum_activeFactors

/-- info: 'JainFirst.Simplified.intersection_of_witnessesAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Simplified.intersection_of_witnessesAt

/-- info: 'SmallHamiltonianSupport.maslov_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SmallHamiltonianSupport.maslov_nonneg

/-- info: 'SmallHamiltonianSupport.energy_le_of_maslov_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SmallHamiltonianSupport.energy_le_of_maslov_zero

/-- info: 'SmallHamiltonianSupport.degree_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SmallHamiltonianSupport.degree_support

/-- info: 'PrimitiveUnitInjectivity.scalar_leftInverse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PrimitiveUnitInjectivity.scalar_leftInverse

/-- info: 'PrimitiveUnitInjectivity.scalar_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PrimitiveUnitInjectivity.scalar_injective

/-- info: 'PrimitiveUnitInjectivity.functional_of_unit_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PrimitiveUnitInjectivity.functional_of_unit_coord

/-- info: 'PrimitiveUnitInjectivity.functional_of_nonzero_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PrimitiveUnitInjectivity.functional_of_nonzero_residue

/-- info: 'PrimitiveUnitInjectivity.scalar_injective_of_nonzero_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PrimitiveUnitInjectivity.scalar_injective_of_nonzero_residue

/-- info: 'NilpotentTorusCoefficients.perturbation_square' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NilpotentTorusCoefficients.perturbation_square

/-- info: 'NilpotentTorusCoefficients.perturbation_mul_inverse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NilpotentTorusCoefficients.perturbation_mul_inverse

/-- info: 'NilpotentTorusCoefficients.monodromy_inverse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NilpotentTorusCoefficients.monodromy_inverse

/-- info: 'NilpotentTorusCoefficients.hemisphere_sum_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NilpotentTorusCoefficients.hemisphere_sum_zero

/-- info: 'MatrixDerivativeHomotopy.map_mul_leibniz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MatrixDerivativeHomotopy.map_mul_leibniz

/-- info: 'MatrixDerivativeHomotopy.map_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MatrixDerivativeHomotopy.map_scalar

/-- info: 'MatrixDerivativeHomotopy.derivative_nullhomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MatrixDerivativeHomotopy.derivative_nullhomotopy

/-- info: 'PolynomialCirculation.coeff_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialCirculation.coeff_encoded

/-- info: 'PolynomialCirculation.encoded_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialCirculation.encoded_ne_zero

/-- info: 'PolynomialCirculation.sum_encoded_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialCirculation.sum_encoded_eq_zero

/-- info: 'PolynomialCirculation.rationalEncoded_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialCirculation.rationalEncoded_ne_zero

/-- info: 'PolynomialCirculation.sum_rationalEncoded_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialCirculation.sum_rationalEncoded_eq_zero

/-- info: 'PolynomialCirculation.exists_nowhere_zero_rational_encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolynomialCirculation.exists_nowhere_zero_rational_encoding

/-- info: 'JainFirst.Graph.exists_rational_weightFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Graph.exists_rational_weightFlow

/-- info: 'JainFirst.trine_double_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.trine_double_lifts

/-- info: 'JainFirst.trine_relative_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.trine_relative_ext

/-- info: 'JainFirst.Floer.zeroDifferentialCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.zeroDifferentialCoordinates

/-- info: 'JainFirst.Floer.splitTorusCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.splitTorusCoordinates

/-- info: 'JainFirst.PaperFaithful.finiteQuotient_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finiteQuotient_coordinate

/-- info: 'JainFirst.PaperFaithful.finiteSplitDifferential_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finiteSplitDifferential_zero

/-- info: 'JainFirst.PaperFaithful.CO.groundClosedOpenZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.CO.groundClosedOpenZero

/-- info: 'JainFirst.PaperFaithful.finiteCO_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finiteCO_scalar

/-- info: 'JainFirst.PaperFaithful.finite_hemisphere_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finite_hemisphere_zero

/-- info: 'JainFirst.PaperFaithful.finiteGraphCOZero_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.finiteGraphCOZero_injective

/-- info: 'JainFirst.PaperFaithful.splitGenerates_of_finiteSmith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.splitGenerates_of_finiteSmith

/-- info: 'JainFirst.AInfinityCategory.OneSidedTwistedComplex.mapHomCohomology_bijective_of_builtFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.AInfinityCategory.OneSidedTwistedComplex.mapHomCohomology_bijective_of_builtFrom

/-- info: 'JainFirst.PaperFaithful.Pearl2.Incidence.ordinaryProductFirstIncidence_eventually_card_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.Incidence.ordinaryProductFirstIncidence_eventually_card_one

/-- info: 'JainFirst.PaperFaithful.Pearl2.MiddleUnary.middleBoundary_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.MiddleUnary.middleBoundary_phases

/-- info: 'JainFirst.PaperFaithful.Pearl2.MiddleUnary.middleNormalJacobian_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.MiddleUnary.middleNormalJacobian_ne_zero

/-- info: 'JainFirst.PaperFaithful.Pearl2.MiddleUnary.middleAssembly_class_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.Pearl2.MiddleUnary.middleAssembly_class_parity

/-- info: 'JainFirst.Unconditional.PSS.SelectedUnaryFibres.firstCount_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.SelectedUnaryFibres.firstCount_zero

/-- info: 'JainFirst.Unconditional.PSS.SelectedUnaryFibres.middleCount_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.SelectedUnaryFibres.middleCount_zero

/-- info: 'JainFirst.Unconditional.PSS.SelectedForwardCaps.threeCycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.SelectedForwardCaps.threeCycles

/-- info: 'JainFirst.Unconditional.PSS.evenDetector_of_threeCycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.evenDetector_of_threeCycles

/-- info: 'JainFirst.Unconditional.PSS.homComplex_homology_zero_nontrivial_of_split_on_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.homComplex_homology_zero_nontrivial_of_split_on_support

/-- info: 'JainFirst.Simplified.evenSelfClasses_of_forwardSplitModels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Simplified.evenSelfClasses_of_forwardSplitModels

/-- info: 'JainFirst.EquatorJacobian.parameterIdeal_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.EquatorJacobian.parameterIdeal_prime

/-- info: 'JainFirst.EquatorJacobian.criticalParameter_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.EquatorJacobian.criticalParameter_notMem

/-- info: 'JainFirst.EquatorJacobian.quotientParameter_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.EquatorJacobian.quotientParameter_regular

/-- info: 'JainFirst.EquatorJacobian.parameterIdeal_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.EquatorJacobian.parameterIdeal_univ

/-- info: 'JainFirst.EquatorJacobian.residueEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.EquatorJacobian.residueEquiv

/-- info: 'JainFirst.EquatorJacobian.square_mul_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.EquatorJacobian.square_mul_partial

/-- info: 'JainFirst.LaurentCorners.differential_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.differential_mul

/-- info: 'JainFirst.LaurentCorners.differential_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.differential_sq

/-- info: 'JainFirst.LaurentCorners.corner_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.corner_idempotent

/-- info: 'JainFirst.LaurentCorners.projection_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.projection_map

/-- info: 'JainFirst.LaurentCorners.projection_survives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.projection_survives

/-- info: 'JainFirst.LaurentCorners.vanishingCorner_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.vanishingCorner_map

/-- info: 'JainFirst.LaurentCorners.residueCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.residueCorner

/-- info: 'JainFirst.LaurentCorners.cornerTower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.cornerTower

/-- info: 'JainFirst.LaurentCorners.parameterHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.parameterHomotopy

/-- info: 'JainFirst.LaurentCorners.laurentCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.laurentCorner

/-- info: 'JainFirst.retract_projection_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.retract_projection_idempotent

/-- info: 'JainFirst.retract_projection_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.retract_projection_ne_zero

/-- info: 'JainFirst.AInfinityCategory.nontrivial_of_retract_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.AInfinityCategory.nontrivial_of_retract_corner

/-- info: 'JainFirst.FiniteMatrixPresentation.exists_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.FiniteMatrixPresentation.exists_corner

/-- info: 'JainFirst.PairHomComparison.pull_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PairHomComparison.pull_corner

/-- info: 'JainFirst.mixed_of_laurent_retracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.mixed_of_laurent_retracts

/-- info: 'JainFirst.Simplified.jainFirstConjecture_of_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Simplified.jainFirstConjecture_of_witnesses
