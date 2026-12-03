module

public import JainFirst.Pairwise.CobordismFixedBoundaryWeightedIndex

/-! Axiom guards for the actual section differentiability and the conditional positive-index consequence. -/

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.section_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.section_smooth

/-- info: 'JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.section_hasFDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData.section_hasFDerivAt_zero

/-- info: 'JainFirst.Pairwise.cobordismFixedBoundary_actualWeightedIndex_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cobordismFixedBoundary_actualWeightedIndex_pos
