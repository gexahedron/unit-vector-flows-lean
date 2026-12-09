module

import JainFirst.PaperFaithful.LocalSteps
import JainFirst.PaperFaithful.TorusAlgebra
import JainFirst.PaperFaithful.OpenReduction
import JainFirst.Floer.V6.Nonbypass
import all JainFirst.Floer.V4.GraphCountConstruction

/-!
# Exact statements and dependency audit for the partial M9 work

The final two commands expose the existing construction premise in full. No
citations-only theorem is claimed by this audit.
-/

#check JainFirst.PaperFaithful.triangle_boundarySum_eq_zero
#check JainFirst.PaperFaithful.graph_vertexEdgePotentials_zero
#check JainFirst.PaperFaithful.torus_algebraic_step
#check JainFirst.PaperFaithful.jainFirstConjecture_of_openChordConstruction

#print axioms JainFirst.PaperFaithful.triangle_boundarySum_eq_zero
#print axioms JainFirst.PaperFaithful.graph_vertexEdgePotentials_zero
#print axioms JainFirst.PaperFaithful.torus_algebraic_step
#print axioms JainFirst.PaperFaithful.jainFirstConjecture_of_openChordConstruction

#check JainFirst.Floer.V4.nontrivial_targetEnd_of_exactCountExtension
#check JainFirst.Floer.V4.cohomologyMap_ne_zero_of_exactCountExtension
#check JainFirst.Floer.V4.isEmpty_generators_of_zero_mixedDifferential
#check JainFirst.Floer.V6.comp_ne_zero_of_cohomologicalUnits
#check JainFirst.Floer.V6.isEmpty_generators_of_zero_mixedDifferential

#print axioms JainFirst.Floer.V4.nontrivial_targetEnd_of_exactCountExtension
#print axioms JainFirst.Floer.V4.cohomologyMap_ne_zero_of_exactCountExtension
#print axioms JainFirst.Floer.V4.isEmpty_generators_of_zero_mixedDifferential
#print axioms JainFirst.Floer.V6.comp_ne_zero_of_cohomologicalUnits
#print axioms JainFirst.Floer.V6.isEmpty_generators_of_zero_mixedDifferential

#print JainFirst.Floer.V4.CountLevelConstruction
#print JainFirst.Floer.V4.GraphCountPremises
