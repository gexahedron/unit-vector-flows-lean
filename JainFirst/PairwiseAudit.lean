module

public import JainFirst.Pairwise
import TauCeti.Analysis.Complex.Conformal.LocalIndex
import TauCeti.Topology.VectorBundle.Contractible

/-! # Exact graph target, pairwise inputs and supporting axiom checks -/

example : JainFirst.Pairwise.WitnessConstruction → JainFirst.JainFirstConjecture.{u,v} :=
  JainFirst.Pairwise.jainFirstConjecture_of_witnesses

/-- info: 'JainFirst.Pairwise.CappedWeightCancellation.cap_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CappedWeightCancellation.cap_independent

/-- info: 'JainFirst.Pairwise.CappedWeightCancellation.gluing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CappedWeightCancellation.gluing

/-- info: 'JainFirst.Pairwise.trineChart_is_unit_trine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.trineChart_is_unit_trine

/-- info: 'JainFirst.Pairwise.chart_positive_branch_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.chart_positive_branch_unique

/-- info: 'JainFirst.Pairwise.ParityMarkedCounts.total_eq_even_add_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ParityMarkedCounts.total_eq_even_add_odd

/-- info: 'JainFirst.Pairwise.ParityMarkedCounts.odd_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ParityMarkedCounts.odd_product

/-- info: 'JainFirst.Pairwise.ParityMarkedCounts.commute_of_odd_boundary' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ParityMarkedCounts.commute_of_odd_boundary

/-- info: 'JainFirst.Pairwise.ParityMarkedCounts.commute_of_marked_square_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ParityMarkedCounts.commute_of_marked_square_zero

/-- info: 'JainFirst.Pairwise.ParityMarkedCounts.local_pair_mark' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ParityMarkedCounts.local_pair_mark

/-- info: 'JainFirst.Pairwise.ParityMarkedCounts.equal_bubble_marks_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ParityMarkedCounts.equal_bubble_marks_cancel

/-- info: 'JainFirst.Pairwise.ReversalCancellation.reversal_differential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ReversalCancellation.reversal_differential

/-- info: 'JainFirst.Pairwise.ReversalCancellation.relation_of_reversal_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ReversalCancellation.relation_of_reversal_continuation

/-- info: 'JainFirst.Pairwise.ReversalCancellation.differential_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ReversalCancellation.differential_eq_zero

/-- info: 'JainFirst.Pairwise.ReversalCancellation.zero_of_square_reversal_and_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ReversalCancellation.zero_of_square_reversal_and_parity

/-- info: 'JainFirst.Pairwise.quadratic_barrier_transformed_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.quadratic_barrier_transformed_equation

/-- info: 'JainFirst.Pairwise.scalar_strip_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.scalar_strip_nonpos

/-- info: 'JainFirst.Pairwise.scalar_strip_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.scalar_strip_zero

/-- info: 'JainFirst.Pairwise.scalar_strip_zero_DD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.scalar_strip_zero_DD

/-- info: 'JainFirst.Pairwise.scalar_strip_zero_ND' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.scalar_strip_zero_ND

/-- info: 'JainFirst.Pairwise.scalar_strip_zero_DN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.scalar_strip_zero_DN

/-- info: 'JainFirst.Pairwise.second_deriv_mul_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.second_deriv_mul_at

/-- info: 'JainFirst.Pairwise.localMax_second_deriv_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.localMax_second_deriv_nonpos

/-- info: 'JainFirst.Pairwise.no_positive_local_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.no_positive_local_max

/-- info: 'JainFirst.Pairwise.strip_nonpos_of_local_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.strip_nonpos_of_local_max

/-- info: 'JainFirst.Pairwise.strip_nonpos_of_strict_operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.strip_nonpos_of_strict_operator

/-- info: 'JainFirst.Pairwise.interval_left_derivative_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.interval_left_derivative_nonpos

/-- info: 'JainFirst.Pairwise.interval_right_derivative_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.interval_right_derivative_nonneg

/-- info: 'JainFirst.Pairwise.strip_nonpos_of_inward_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.strip_nonpos_of_inward_boundary

/-- info: 'JainFirst.Pairwise.quadraticBarrier_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.quadraticBarrier_hasDerivAt

/-- info: 'JainFirst.Pairwise.quadraticBarrier_second_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.quadraticBarrier_second_deriv

/-- info: 'JainFirst.Pairwise.quadraticBarriers_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.quadraticBarriers_positive

/-- info: 'JainFirst.Pairwise.strip_nonpos_of_strict_operator_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.strip_nonpos_of_strict_operator_mixed

/-- info: 'JainFirst.Pairwise.quadraticBarriers_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.quadraticBarriers_one_le

/-- info: 'JainFirst.Pairwise.neumann_left_barrier_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.neumann_left_barrier_derivative

/-- info: 'JainFirst.Pairwise.neumann_right_barrier_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.neumann_right_barrier_derivative

/-- info: 'JainFirst.Pairwise.TorusInvolutionCancellation.sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TorusInvolutionCancellation.sum_eq_zero

/-- info: 'JainFirst.Pairwise.TorusInvolutionCancellation.marked_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TorusInvolutionCancellation.marked_sum_eq_zero

/-- info: 'JainFirst.Pairwise.TorusInvolutionCancellation.winding_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TorusInvolutionCancellation.winding_ne_zero

/-- info: 'JainFirst.Pairwise.TorusInvolutionCancellation.winding_ne_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TorusInvolutionCancellation.winding_ne_neg

/-- info: 'JainFirst.Pairwise.TwoBlockAcyclicity.triangular_square_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TwoBlockAcyclicity.triangular_square_zero

/-- info: 'JainFirst.Pairwise.TwoBlockAcyclicity.triangular_square_apply_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TwoBlockAcyclicity.triangular_square_apply_eq_zero

/-- info: 'JainFirst.Pairwise.TwoBlockAcyclicity.lower_of_total_and_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TwoBlockAcyclicity.lower_of_total_and_upper

/-- info: 'JainFirst.Pairwise.TwoBlockAcyclicity.upper_of_total_and_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TwoBlockAcyclicity.upper_of_total_and_lower

/-- info: 'JainFirst.Pairwise.TwoBlockAcyclicity.total_of_upper_and_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TwoBlockAcyclicity.total_of_upper_and_lower

/-- info: 'JainFirst.Pairwise.VertexStrips.count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.VertexStrips.count_eq

/-- info: 'JainFirst.Pairwise.VertexStrips.count_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.VertexStrips.count_zero

/-- info: 'JainFirst.Pairwise.trineChart_mem_trine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.trineChart_mem_trine

/-- info: 'JainFirst.Pairwise.ChainRetract.acyclic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.ChainRetract.acyclic

/-- info: 'JainFirst.Pairwise.EdgeComparison.torus_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.EdgeComparison.torus_acyclic

/-- info: 'JainFirst.Pairwise.edgeStage_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.edgeStage_univ

/-- info: 'JainFirst.Pairwise.edgeStage_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.edgeStage_empty

/-- info: 'JainFirst.Pairwise.mem_base_torus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mem_base_torus

/-- info: 'JainFirst.Pairwise.VertexProduct.matrix_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.VertexProduct.matrix_zero

/-- info: 'JainFirst.Pairwise.GraphStripWitness.base_nonacyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphStripWitness.base_nonacyclic

/-- info: 'JainFirst.Pairwise.GraphStripWitness.stage_nonacyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphStripWitness.stage_nonacyclic

/-- info: 'JainFirst.Pairwise.GraphStripWitness.intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphStripWitness.intersection

/-- info: 'JainFirst.Pairwise.graphCirculation_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.graphCirculation_conserved

/-- info: 'JainFirst.Pairwise.graphCirculation_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.graphCirculation_vertex

/-- info: 'JainFirst.Pairwise.jainFirstConjecture_of_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.jainFirstConjecture_of_witnesses

/-- info: 'JainFirst.Graph.exists_rational_weightFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Graph.exists_rational_weightFlow

/-- info: 'JainFirst.Graph.exists_unitFlow_of_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Graph.exists_unitFlow_of_cubic

/-- info: 'JainFirst.Graph.sphereIntersection_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Graph.sphereIntersection_iff

/-- info: 'JainFirst.Unconditional.PSS.sum_isolatedStrip_eq_splitCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PSS.sum_isolatedStrip_eq_splitCoeff

/-- info: 'JainFirst.Floer.nonempty_chord_iff_of_zero_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.nonempty_chord_iff_of_zero_hamiltonian

/-- info: 'TauCeti.exists_continuous_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.exists_continuous_frame

/-- info: 'TauCeti.HomologicalOrientation.degree_eq_sum_localIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.degree_eq_sum_localIndex

/-- info: 'TauCeti.HomologicalOrientation.localDegree_eq_sum_localIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.localDegree_eq_sum_localIndex

/-- info: 'TauCeti.HomologicalOrientation.localDegree_eq_localIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.localDegree_eq_localIndex

/-- info: 'TauCeti.HomologicalOrientation.localDegree_eq_of_homotopy_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.localDegree_eq_of_homotopy_of_isCompact

/-- info: 'TauCeti.HomologicalOrientation.degree_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.degree_eq_of_homotopy

/-- info: 'TauCeti.HomologicalOrientation.localIndex_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.localIndex_congr

/-- info: 'TauCeti.HomologicalOrientation.localIndex_eq_analyticOrderNatAt_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.localIndex_eq_analyticOrderNatAt_sub

/-- info: 'TauCeti.HomologicalOrientation.localIndex_pos_iff_of_analyticAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.localIndex_pos_iff_of_analyticAt

/-- info: 'TauCeti.HomologicalOrientation.localIndex_comap_eq_analyticOrderNatAt_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.localIndex_comap_eq_analyticOrderNatAt_sub

/-- info: 'TauCeti.HomologicalOrientation.localIndex_comap_pos_iff_of_analyticAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.HomologicalOrientation.localIndex_comap_pos_iff_of_analyticAt

/-- info: 'JainFirst.Pairwise.EdgeShear.normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.EdgeShear.normalization

/-- info: 'JainFirst.Pairwise.EdgeShear.periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.EdgeShear.periodic

/-- info: 'JainFirst.Pairwise.EdgeShear.potential_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.EdgeShear.potential_hasDerivAt

/-- info: 'JainFirst.Pairwise.EdgeShear.shift_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.EdgeShear.shift_hasDerivAt

/-- info: 'JainFirst.Pairwise.EdgeShear.exists_positive_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.EdgeShear.exists_positive_slope
