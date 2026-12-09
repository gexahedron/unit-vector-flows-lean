module

import JainFirst.PaperFaithful.Domains
import JainFirst.PaperFaithful.Coefficients
import JainFirst.PaperFaithful.PearlSteps
import JainFirst.PaperFaithful.LocalModels
import JainFirst.PaperFaithful.ReducedConstruction
import JainFirst.PaperFaithful.TorusPotentials
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.LocalModels

/-!
# Declaration and dependency receipt for the M9b partial contribution

This file checks only the new contribution. The residual main theorem is conditional;
its premise is printed explicitly. No assertion of a completed three-class theorem is made.
-/

#check JainFirst.PaperFaithful.thetaGraph_loopless
#print axioms JainFirst.PaperFaithful.thetaGraph_loopless

#check JainFirst.PaperFaithful.thetaGraph_cubic
#print axioms JainFirst.PaperFaithful.thetaGraph_cubic

#check JainFirst.PaperFaithful.thetaGraph_bridgeless
#print axioms JainFirst.PaperFaithful.thetaGraph_bridgeless

#check JainFirst.PaperFaithful.exists_compatible_theta_lifts
#print axioms JainFirst.PaperFaithful.exists_compatible_theta_lifts

#check JainFirst.PaperFaithful.windingCocycle_closed
#print axioms JainFirst.PaperFaithful.windingCocycle_closed

#check JainFirst.PaperFaithful.criticalRoots_sq
#print axioms JainFirst.PaperFaithful.criticalRoots_sq

#check JainFirst.PaperFaithful.coefficient_normalization
#print axioms JainFirst.PaperFaithful.coefficient_normalization

#check JainFirst.PaperFaithful.triangle_evaluationCounts_equal
#print axioms JainFirst.PaperFaithful.triangle_evaluationCounts_equal

#check JainFirst.PaperFaithful.triangle_pearl_operations_zero
#print axioms JainFirst.PaperFaithful.triangle_pearl_operations_zero

#check JainFirst.PaperFaithful.triangle_pearl_even_nonzero
#print axioms JainFirst.PaperFaithful.triangle_pearl_even_nonzero

#check JainFirst.PaperFaithful.sourceSelfNonzero_of_periodicProducts
#print axioms JainFirst.PaperFaithful.sourceSelfNonzero_of_periodicProducts

#check JainFirst.PaperFaithful.torus_product_fibres_finite
#print axioms JainFirst.PaperFaithful.torus_product_fibres_finite

#check JainFirst.PaperFaithful.torus_potentials_product
#print axioms JainFirst.PaperFaithful.torus_potentials_product

set_option pp.universes true in
#check JainFirst.PaperFaithful.countLevelConstruction_of_residual
#print axioms JainFirst.PaperFaithful.countLevelConstruction_of_residual

set_option pp.universes true in
#check JainFirst.PaperFaithful.jainFirstConjecture_of_residualCountConstruction
#print axioms JainFirst.PaperFaithful.jainFirstConjecture_of_residualCountConstruction

#check JainFirst.PaperFaithful.sourceSelfNonzero_of_localPearlModels
#print axioms JainFirst.PaperFaithful.sourceSelfNonzero_of_localPearlModels

#check JainFirst.PaperFaithful.vertexWeights_inverse_sum
#print axioms JainFirst.PaperFaithful.vertexWeights_inverse_sum

#check JainFirst.PaperFaithful.sourceSelfNonzero_of_graphLocalPearlModels
#print axioms JainFirst.PaperFaithful.sourceSelfNonzero_of_graphLocalPearlModels

#print JainFirst.PaperFaithful.AnalyticPremises
#print JainFirst.PaperFaithful.ResidualGraphPremises
#print JainFirst.PaperFaithful.ResidualCountConstruction

#print JainFirst.PaperFaithful.LocalPearlModels
#print JainFirst.PaperFaithful.GraphLocalPearlModels
