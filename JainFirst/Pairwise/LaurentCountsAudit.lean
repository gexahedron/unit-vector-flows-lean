module

public import JainFirst.Pairwise.DiscreteLaurentCounts
public import JainFirst.Pairwise.LaurentStageCounts
public import JainFirst.Pairwise.NativeLaurentCounts
public import JainFirst.Pairwise.LabelledLaurentArea
public import JainFirst.Pairwise.LaurentGraphEndpoint
public import JainFirst.Pairwise.SemilinearVertexCancellation

/-!
Focused audit of the complete discrete Laurent count route. The endpoint is
conditional on constructing actual geometry; neither energy-bounded finiteness,
the relative area normalization, the square identities nor the edge comparison
is asserted by the coefficient construction alone.
-/

/-- info: 'JainFirst.Pairwise.DiscreteLaurentCounts.degree_support_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.DiscreteLaurentCounts.degree_support_of_energy

/-- info: 'JainFirst.Pairwise.DiscreteLaurentCounts.monomialFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.DiscreteLaurentCounts.monomialFamily

/-- info: 'JainFirst.Pairwise.DiscreteLaurentCounts.count_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.DiscreteLaurentCounts.count_coeff

/-- info: 'JainFirst.Pairwise.DiscreteLaurentCounts.coefficientEquiv_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.DiscreteLaurentCounts.coefficientEquiv_variable

/-- info: 'JainFirst.Pairwise.DiscreteLaurentCounts.count_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.DiscreteLaurentCounts.count_map

/-- info: 'JainFirst.Pairwise.DiscreteLaurentCounts.hsum_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.DiscreteLaurentCounts.hsum_transport

/-- info: 'JainFirst.Pairwise.DiscreteLaurentCounts.count_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.DiscreteLaurentCounts.count_product

/-- info: 'JainFirst.Pairwise.DiscreteLaurentCounts.count_eq_zero_of_scalar_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.DiscreteLaurentCounts.count_eq_zero_of_scalar_involution

/-- info: 'JainFirst.Pairwise.LaurentStageCounts.matrix_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.LaurentStageCounts.matrix_coeff

/-- info: 'JainFirst.Pairwise.LaurentStageCounts.matrix_zero_of_degree_sums_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.LaurentStageCounts.matrix_zero_of_degree_sums_zero

/-- info: 'JainFirst.Pairwise.GraphCoefficients.canonicalLaurentStageCounts_of_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.canonicalLaurentStageCounts_of_energy

/-- info: 'JainFirst.Pairwise.GraphCoefficients.stageIsolatedTotalDegree_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.stageIsolatedTotalDegree_support

/-- info: 'JainFirst.Pairwise.GraphCoefficients.eventually_stageStripTotalDegree_eq_two_level_of_cut_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.eventually_stageStripTotalDegree_eq_two_level_of_cut_controls

/-- info: 'JainFirst.Pairwise.LabelledLaurentArea.area_eq_of_boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.LabelledLaurentArea.area_eq_of_boundary_zero

/-- info: 'JainFirst.Pairwise.LabelledLaurentArea.energy_eq_degree_add_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.LabelledLaurentArea.energy_eq_degree_add_offset

/-- info: 'JainFirst.Pairwise.LabelledLaurentArea.energy_degree_bound_of_bounded_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.LabelledLaurentArea.energy_degree_bound_of_bounded_correction

/-- info: 'JainFirst.Pairwise.LabelledLaurentArea.degree_support_of_equal_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.LabelledLaurentArea.degree_support_of_equal_ends

/-- info: 'JainFirst.Pairwise.LaurentCountWitness.intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.LaurentCountWitness.intersection

/-- info: 'JainFirst.Pairwise.jainFirstConjecture_of_laurentCountWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.jainFirstConjecture_of_laurentCountWitnesses
