module

public import JainFirst.Simplified
import JainFirst.SmallHamiltonianSupport

/-! # Exact conditional target and axiom audit for the simplified proof -/

example : JainFirst.Simplified.WitnessConstruction → JainFirst.JainFirstConjecture :=
  JainFirst.Simplified.jainFirstConjecture_of_witnesses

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

/-- info: 'JainFirst.LaurentCorners.vanishingCorner_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.vanishingCorner_map

/-- info: 'JainFirst.LaurentCorners.residueCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.residueCorner

/-- info: 'JainFirst.retract_projection_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.retract_projection_idempotent

/-- info: 'JainFirst.retract_projection_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.retract_projection_ne_zero

/-- info: 'JainFirst.AInfinityCategory.nontrivial_of_retract_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.AInfinityCategory.nontrivial_of_retract_corner

/-- info: 'JainFirst.Unconditional.PSS.minimalDisc_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.minimalDisc_bit

/-- info: 'FiniteJetIdealCertificate.span_coefficients_le_of_square_relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteJetIdealCertificate.span_coefficients_le_of_square_relations

/-- info: 'TopProductJet.prod_eq_of_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopProductJet.prod_eq_of_nilpotent

/-- info: 'JainFirst.PaperFaithful.ClosedOpenJet.variables_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.ClosedOpenJet.variables_pow

/-- info: 'JainFirst.PaperFaithful.sourceClosedOpenJet_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.sourceClosedOpenJet_injective

/-- info: 'JainFirst.PaperFaithful.splitGenerates_of_countedGeneration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.PaperFaithful.splitGenerates_of_countedGeneration

/-- info: 'JainFirst.LaurentCorners.formalCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.formalCorner

/-- info: 'FiniteContractionCorrection.corrected_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteContractionCorrection.corrected_contraction

/-- info: 'JainFirst.FiniteMatrixPresentation.exists_corner_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.FiniteMatrixPresentation.exists_corner_of

/-- info: 'SeveralInfinitesimals.pathWeight_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SeveralInfinitesimals.pathWeight_xor

/-- info: 'SeveralInfinitesimals.pathWeight_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SeveralInfinitesimals.pathWeight_square

/-- info: 'SeveralInfinitesimals.commute_of_square_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SeveralInfinitesimals.commute_of_square_zero

/-- info: 'SeveralRaisingOperators.eq_zero_of_comp_eq_zero_of_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SeveralRaisingOperators.eq_zero_of_comp_eq_zero_of_leftInverse

/-- info: 'SeveralRaisingOperators.exists_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SeveralRaisingOperators.exists_predecessor

/-- info: 'SeveralRaisingOperators.eq_zero_of_product_raising' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SeveralRaisingOperators.eq_zero_of_product_raising

/-- info: 'JainFirst.Unconditional.PSS.ProductInfinitesimalStrips.differential_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.ProductInfinitesimalStrips.differential_zero

/-- info: 'JainFirst.Simplified.evenSelfClasses_of_productSelfModels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Simplified.evenSelfClasses_of_productSelfModels

/-- info: 'IteratedDualNumbers.unit_of_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IteratedDualNumbers.unit_of_constant

/-- info: 'IteratedDualNumbers.eq_zero_of_partials_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IteratedDualNumbers.eq_zero_of_partials_mul

/-- info: 'FiniteJetIdealCertificate.coefficients_are_potential_multiples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FiniteJetIdealCertificate.coefficients_are_potential_multiples

/-- info: 'LocalMatrixSurvival.closed_unit_inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalMatrixSurvival.closed_unit_inverse

/-- info: 'LocalMatrixSurvival.projection_boundary_of_unit_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalMatrixSurvival.projection_boundary_of_unit_complement

/-- info: 'LocalMatrixSurvival.projection_survives_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LocalMatrixSurvival.projection_survives_residue

/-- info: 'JainFirst.LaurentCorners.projection_survives_constantCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.projection_survives_constantCoeff

/-- info: 'JainFirst.LaurentCorners.vanishingCorner_constantCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.LaurentCorners.vanishingCorner_constantCoeff

/-- info: 'JainFirst.DirectTwistMatrices.bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DirectTwistMatrices.bijective

/-- info: 'JainFirst.DirectTwistMatrices.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.DirectTwistMatrices.presentation

/-- info: 'JainFirst.mixed_of_direct_formal_retracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.mixed_of_direct_formal_retracts

/-- info: 'JainFirst.Simplified.jainFirstConjecture_of_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Simplified.jainFirstConjecture_of_witnesses
