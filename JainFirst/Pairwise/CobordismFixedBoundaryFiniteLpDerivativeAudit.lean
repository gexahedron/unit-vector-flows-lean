module

import JainFirst.Pairwise.CobordismFixedBoundarySupportedLpDerivative
import JainFirst.Pairwise.CobordismFixedBoundaryFiniteLpDerivative

open JainFirst.Pairwise JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData

/-- info: 'JainFirst.Pairwise.exists_cobordismFixedBoundary_supportedFiniteCompatibleVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_cobordismFixedBoundary_supportedFiniteCompatibleVariation

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.supportedFiniteCoefficients_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supportedFiniteCoefficients_smooth

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.supportedFiniteZerothResidual_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supportedFiniteZerothResidual_eq_physical

/-- info: 'JainFirst.Pairwise.exists_cobordismFixedBoundary_supportedFinite_weightedDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_cobordismFixedBoundary_supportedFinite_weightedDerivative
