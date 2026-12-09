module

import JainFirst.PaperFaithful.CO.Fields
import JainFirst.PaperFaithful.CO.GraphTorus
import JainFirst.PaperFaithful.CO.Smith
import JainFirst.PaperFaithful.CO.Complexes
import JainFirst.PaperFaithful.CO.GraphOpenClosed
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.Smith
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.PaperFaithful.CO.OpenClosed
import all JainFirst.PaperFaithful.CO.Units
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.CO.Comparison

/-!
# COC signature and kernel receipt

CE07 / CE08 / CE09 / AD08 / AD10 / AD11: this file prints the precise conditional
statements and their kernel dependencies. It does not turn their open hypotheses into
axioms, and it does not claim that the underlying geometric models have been constructed.
-/

set_option pp.universes true
set_option pp.proofs false

#check @JainFirst.PaperFaithful.CO.countedComplex_eq
#check @JainFirst.PaperFaithful.CO.restrictedComplex_eq_hochschildComplex
#check @JainFirst.PaperFaithful.CO.endComplex_eq_homComplex
#check @JainFirst.PaperFaithful.CO.marked_solves
#check @JainFirst.PaperFaithful.CO.restrictedCochain_closed
#check @JainFirst.PaperFaithful.CO.nullary_restrictedCochain
#check @JainFirst.PaperFaithful.CO.nullaryCycle_even
#check @JainFirst.PaperFaithful.CO.quantumIncidence_empty
#check @JainFirst.PaperFaithful.CO.sourceCharacter_apply
#check @JainFirst.PaperFaithful.CO.countedUnits
#check @JainFirst.PaperFaithful.CO.countedUnits_normalization
#check @JainFirst.PaperFaithful.CO.homologyMap_bijective_of_comparison_homotopy
#check @JainFirst.PaperFaithful.CO.unitPreservingHomotopy_of_mixedUnitAction
#check @JainFirst.PaperFaithful.CO.unitPreservingHomotopy_of_action_homotopy
#check @JainFirst.PaperFaithful.CO.unitPairTwistedUnits
#check @JainFirst.PaperFaithful.CO.barUnit_mem_range_of_cardy
#check @JainFirst.PaperFaithful.CO.torusSplitGenerates_of_cardy_unitPair
#check @JainFirst.PaperFaithful.CO.koszulTarget
#check @JainFirst.PaperFaithful.CO.torusCO_bijective_of_divisor_normalization
#check @JainFirst.PaperFaithful.CO.torusSelfNonzero_of_CO_injective
#check @JainFirst.PaperFaithful.CO.torusMap_bijective_of_pearl_square
#check @JainFirst.PaperFaithful.CO.injective_of_smithCTransfer
#check @JainFirst.PaperFaithful.CO.graphClosedOpen_injective_of_smithC
#check @JainFirst.PaperFaithful.CO.completedGraphCOZero_bijective_of_Koszul_normalization
#check @JainFirst.PaperFaithful.CO.universalTorusSelfNonzero_of_Koszul_normalization
#check @JainFirst.PaperFaithful.CO.comparisonField_of_counted_identities

#print JainFirst.PaperFaithful.CO.UniversalTorusNormalization
#print JainFirst.PaperFaithful.CO.GraphSmithCTransfer
#print JainFirst.PaperFaithful.CO.SmithCTransfer
#print JainFirst.PaperFaithful.CO.graphOpenClosed
#print JainFirst.PaperFaithful.CO.quantumOppositeIncidence
#print JainFirst.PaperFaithful.CO.DiscChoices
#print JainFirst.PaperFaithful.CO.IncidenceFinite
#print JainFirst.PaperFaithful.CO.MarkedMatchesEnds
#print JainFirst.PaperFaithful.CO.MarkedZeroBoundaryForm
#print JainFirst.PaperFaithful.CO.MarkedClassInvariant
#print JainFirst.PaperFaithful.CO.CountParity
#print JainFirst.PaperFaithful.CO.ClosedOpenBoundary
#print JainFirst.PaperFaithful.CO.closedOpen
#print JainFirst.PaperFaithful.CO.closedOpenZero
#print JainFirst.PaperFaithful.CO.IncomingMatchesEnds
#print JainFirst.PaperFaithful.CO.OpenClosedFinite
#print JainFirst.PaperFaithful.CO.hochschildBoundary
#print JainFirst.PaperFaithful.CO.HochschildSquare
#print JainFirst.PaperFaithful.CO.OpenClosedBoundary
#print JainFirst.PaperFaithful.CO.openClosed
#print JainFirst.PaperFaithful.CO.UnitActionBoundary
#print JainFirst.PaperFaithful.CO.completedGraphCOZero

#print axioms JainFirst.PaperFaithful.CO.countedComplex_eq
#print axioms JainFirst.PaperFaithful.CO.restrictedComplex_eq_hochschildComplex
#print axioms JainFirst.PaperFaithful.CO.endComplex_eq_homComplex
#print axioms JainFirst.PaperFaithful.CO.marked_solves
#print axioms JainFirst.PaperFaithful.CO.restrictedCochain_closed
#print axioms JainFirst.PaperFaithful.CO.nullary_restrictedCochain
#print axioms JainFirst.PaperFaithful.CO.nullaryCycle_even
#print axioms JainFirst.PaperFaithful.CO.quantumIncidence_empty
#print axioms JainFirst.PaperFaithful.CO.sourceCharacter_apply
#print axioms JainFirst.PaperFaithful.CO.countedUnits
#print axioms JainFirst.PaperFaithful.CO.countedUnits_normalization
#print axioms JainFirst.PaperFaithful.CO.homologyMap_bijective_of_comparison_homotopy
#print axioms JainFirst.PaperFaithful.CO.unitPreservingHomotopy_of_mixedUnitAction
#print axioms JainFirst.PaperFaithful.CO.unitPreservingHomotopy_of_action_homotopy
#print axioms JainFirst.PaperFaithful.CO.unitPairTwistedUnits
#print axioms JainFirst.PaperFaithful.CO.barUnit_mem_range_of_cardy
#print axioms JainFirst.PaperFaithful.CO.torusSplitGenerates_of_cardy_unitPair
#print axioms JainFirst.PaperFaithful.CO.koszulTarget
#print axioms JainFirst.PaperFaithful.CO.torusCO_bijective_of_divisor_normalization
#print axioms JainFirst.PaperFaithful.CO.torusSelfNonzero_of_CO_injective
#print axioms JainFirst.PaperFaithful.CO.torusMap_bijective_of_pearl_square
#print axioms JainFirst.PaperFaithful.CO.injective_of_smithCTransfer
#print axioms JainFirst.PaperFaithful.CO.graphClosedOpen_injective_of_smithC
#print axioms JainFirst.PaperFaithful.CO.completedGraphCOZero_bijective_of_Koszul_normalization
#print axioms JainFirst.PaperFaithful.CO.universalTorusSelfNonzero_of_Koszul_normalization
#print axioms JainFirst.PaperFaithful.CO.comparisonField_of_counted_identities
