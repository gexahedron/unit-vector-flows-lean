module

public import JainFirst.Pairwise.TrineConstantRegularityAudit
public import JainFirst.Pairwise.TrinePrescribedClassAreaAudit
public import JainFirst.Pairwise.NativeCylindricalTraceAudit
public import JainFirst.Pairwise
import JainFirst.TrineDiagonalPositivity
import TauCeti.Analysis.Complex.Conformal.LocalIndex
import TauCeti.Topology.VectorBundle.Contractible

/-! # Exact graph target, pairwise inputs and supporting axiom checks -/

example : JainFirst.Pairwise.CountWitnessConstruction → JainFirst.JainFirstConjecture.{u,v} :=
  JainFirst.Pairwise.jainFirstConjecture_of_countWitnesses

example : JainFirst.Pairwise.WitnessConstruction → JainFirst.JainFirstConjecture.{u,v} :=
  JainFirst.Pairwise.jainFirstConjecture_of_witnesses

example : JainFirst.Pairwise.WitnessConstruction .increasing → JainFirst.JainFirstConjecture.{u,v} :=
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

/-- info: 'JainFirst.TrineHolomorphicDisc.trineIntersection_eq_sum_diagonalMultiplicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.TrineHolomorphicDisc.trineIntersection_eq_sum_diagonalMultiplicity

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.nativeTrineDoubleLift_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.nativeTrineDoubleLift_spec

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.nativeTrineCharacter_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.nativeTrineCharacter_unique

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.nativeTrineCharacter_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.nativeTrineCharacter_antipode

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.nativeTrineDoubleDegrees_rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.nativeTrineDoubleDegrees_rotate

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.doubleDegree_eq_intersections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.doubleDegree_eq_intersections

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.maslov_eq_doubleDegree_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.maslov_eq_doubleDegree_sum

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.area_eq_doubleDegree_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.area_eq_doubleDegree_sum

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.cleanCircleCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.cleanCircleCharacter

/-- info: 'JainFirst.Pairwise.trineCharacter_eq_stripWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.trineCharacter_eq_stripWeight

/-- info: 'JainFirst.Pairwise.TrineAngles.normalShear_symplectic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAngles.normalShear_symplectic

/-- info: 'JainFirst.Simplification12.balanced_strip_zero_DD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Simplification12.balanced_strip_zero_DD

/-- info: 'JainFirst.Simplification15.BalancedNative.positiveFullStrip_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Simplification15.BalancedNative.positiveFullStrip_energy

/-- info: 'JainFirst.Simplification15.BalancedNative.negativeFullStrip_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Simplification15.BalancedNative.negativeFullStrip_energy

/-- info: 'JainFirst.Pairwise.balancedTangent_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.balancedTangent_regular

/-- info: 'JainFirst.Pairwise.BoundaryWindingParity.semicircle_oddMarks_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.BoundaryWindingParity.semicircle_oddMarks_opposite

/-- info: 'JainFirst.Pairwise.VertexStrips.count_reverseEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.VertexStrips.count_reverseEnds

/-- info: 'JainFirst.Pairwise.VertexProduct.matrix_zero_in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.VertexProduct.matrix_zero_in_order

/-- info: 'JainFirst.Pairwise.GraphTrace.canonicalFlattenedGraph_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.canonicalFlattenedGraph_spec

/-- info: 'JainFirst.Pairwise.EdgeCircleLift.isEmbedding_traceLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.EdgeCircleLift.isEmbedding_traceLift

/-- info: 'JainFirst.Pairwise.EdgeCircleLift.nativeAngularLift_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.EdgeCircleLift.nativeAngularLift_area

/-- info: 'JainFirst.Pairwise.SurgeryTopology.native_end_fundamentalGroup_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.SurgeryTopology.native_end_fundamentalGroup_surjective

/-- info: 'JainFirst.Pairwise.NativePlanarBarrier.image_mem_nhds_of_interior_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativePlanarBarrier.image_mem_nhds_of_interior_fiber

/-- info: 'JainFirst.Pairwise.projectedStrip_avoids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.projectedStrip_avoids

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.cap_diagonal_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.cap_diagonal_order

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.commonCircleCapClass_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.commonCircleCapClass_intersection

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.commonCircleCapClass_boundary_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.commonCircleCapClass_boundary_forward

/-- info: 'JainFirst.Pairwise.NativeTrineWeights.nativeTrineCharacter_commonCircleComplexCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTrineWeights.nativeTrineCharacter_commonCircleComplexCap

/-- info: 'JainFirst.Pairwise.NativeCircleIdentification.commonCircleBoundary_true_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCircleIdentification.commonCircleBoundary_true_eq_chart

/-- info: 'JainFirst.Pairwise.NativeCircleIdentification.commonCircleBoundary_false_eq_other_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCircleIdentification.commonCircleBoundary_false_eq_other_chart

/-- info: 'JainFirst.Pairwise.TrineAmbient.ambientMap_nativeFullForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.ambientMap_nativeFullForm

/-- info: 'JainFirst.Pairwise.TrineAmbient.otherAmbientMap_nativeFullForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.otherAmbientMap_nativeFullForm

/-- info: 'JainFirst.Pairwise.TrineAmbient.branchChart_right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.branchChart_right_inverse

/-- info: 'JainFirst.Pairwise.TrineAmbient.ambientMap_equators_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.ambientMap_equators_iff

/-- info: 'JainFirst.Pairwise.TrineAmbient.ambientMap_real_boundary_trine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.ambientMap_real_boundary_trine

/-- info: 'JainFirst.Pairwise.TrineAmbient.ambientArcs_same_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.ambientArcs_same_ends

/-- info: 'JainFirst.Pairwise.TrineAmbient.otherPositiveAmbientArc_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.otherPositiveAmbientArc_boundaries

/-- info: 'JainFirst.Pairwise.NativeSurgeryHandle.torusAttach_native_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSurgeryHandle.torusAttach_native_lift

/-- info: 'JainFirst.Pairwise.NativeSurgeryHandle.sphereAttach_native_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSurgeryHandle.sphereAttach_native_lift

/-- info: 'JainFirst.Pairwise.DoubleMappingCylinder.isPathConnected_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.DoubleMappingCylinder.isPathConnected_overlap

/-- info: 'JainFirst.Pairwise.NativeSurgeryHandle.homotopic_into_torusEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSurgeryHandle.homotopic_into_torusEnd

/-- info: 'JainFirst.Pairwise.NativeSurgeryHandle.torusEnd_fundamentalGroup_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSurgeryHandle.torusEnd_fundamentalGroup_surjective

/-- info: 'JainFirst.Pairwise.NativePlanarProjection.projectedMap_analyticAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativePlanarProjection.projectedMap_analyticAt

/-- info: 'JainFirst.Pairwise.NativeFloerConfinement.native_strip_mem_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeFloerConfinement.native_strip_mem_window

/-- info: 'JainFirst.Pairwise.commonCircleCap_stripWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.commonCircleCap_stripWeight

/-- info: 'JainFirst.Pairwise.VertexProduct.ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.VertexProduct.ratio

/-- info: 'JainFirst.Pairwise.VertexProduct.insertedWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.VertexProduct.insertedWeight

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseEvaluation_vertexProduct_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseEvaluation_vertexProduct_closed

/-- info: 'JainFirst.Pairwise.GraphCoefficients.insertedStripWeight_common_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.insertedStripWeight_common_ratio

/-- info: 'JainFirst.Pairwise.GraphCoefficients.canonicalStageCounts_weight_inserted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.canonicalStageCounts_weight_inserted

/-- info: 'JainFirst.Pairwise.GraphCoefficients.canonicalStageCounts_inserted_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.canonicalStageCounts_inserted_sum_zero

/-- info: 'JainFirst.Pairwise.GraphCoefficients.insertedGlobalArcWeight_marked_pair_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.insertedGlobalArcWeight_marked_pair_ne_zero

/-- info: 'JainFirst.Pairwise.GraphTrace.globalFlattenedHandle_isLagrangianEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.globalFlattenedHandle_isLagrangianEmbedding

/-- info: 'JainFirst.Pairwise.GraphTrace.globalFlattenedHandle_family_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.globalFlattenedHandle_family_isProperMap

/-- info: 'JainFirst.Pairwise.EdgeCircleLift.nativeSurfaceLift_isLagrangianEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.EdgeCircleLift.nativeSurfaceLift_isLagrangianEmbedding

/-- info: 'JainFirst.Pairwise.SphereCylinder.polarOverlapPoint_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.SphereCylinder.polarOverlapPoint_isOpenEmbedding

/-- info: 'JainFirst.Pairwise.NativeSurgeryHomology.torusToHandlePair_homologyTwo_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSurgeryHomology.torusToHandlePair_homologyTwo_surjective

/-- info: 'JainFirst.Pairwise.NativeSurgeryHomology.area_maslov_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSurgeryHomology.area_maslov_transfer

/-- info: 'JainFirst.Pairwise.TrineAmbient.reciprocal_globalData_singleTube_confinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.reciprocal_globalData_singleTube_confinement

/-- info: 'JainFirst.Pairwise.TrineAmbient.globalData_uniform_confinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.globalData_uniform_confinement

/-- info: 'JainFirst.Pairwise.TrineAmbient.globalIntersection_eq_cleanCircles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.globalIntersection_eq_cleanCircles

/-- info: 'JainFirst.Pairwise.TrineAmbient.globalArcStrip_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.globalArcStrip_energy

/-- info: 'JainFirst.Pairwise.TrineAmbient.globalArcWeight_pair_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.globalArcWeight_pair_eq

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeCommonCircle_relativeBackground_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeCommonCircle_relativeBackground_eq

/-- info: 'JainFirst.Pairwise.GraphCoefficients.canonicalStageCounts_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.canonicalStageCounts_matrix

/-- info: 'JainFirst.Pairwise.NativeContinuationConfinement.native_continuation_mem_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeContinuationConfinement.native_continuation_mem_window

/-- info: 'JainFirst.Pairwise.NativePlanarRigidity.native_strip_constant_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativePlanarRigidity.native_strip_constant_projection

/-- info: 'JainFirst.Floer.exists_uniform_native_planar_collar_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_uniform_native_planar_collar_bound

/-- info: 'JainFirst.Floer.PlanarGraphContinuation.exists_uniform_roundTrip_collar_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.PlanarGraphContinuation.exists_uniform_roundTrip_collar_bound

/-- info: 'JainFirst.Pairwise.jainFirstConjecture_of_countWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.jainFirstConjecture_of_countWitnesses

/-- info: 'JainFirst.Pairwise.WitnessConstruction.toCountWitnessConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.WitnessConstruction.toCountWitnessConstruction

/-- info: 'JainFirst.Pairwise.WindingDeformation.square_and_commute_of_curved_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.WindingDeformation.square_and_commute_of_curved_square

/-- info: 'JainFirst.Pairwise.WindingDeformation.firstJet_windingCount_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.WindingDeformation.firstJet_windingCount_involution

/-- info: 'JainFirst.Pairwise.VertexStrips.scalar_reversal_of_diagonal_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.VertexStrips.scalar_reversal_of_diagonal_gauge

/-- info: 'JainFirst.Pairwise.VertexStrips.count_zero_of_winding_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.VertexStrips.count_zero_of_winding_curvature

/-- info: 'JainFirst.Pairwise.NativeBoundaryWinding.stripWinding_translation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBoundaryWinding.stripWinding_translation

/-- info: 'JainFirst.Pairwise.NativeBoundaryWinding.firstJet_filteredLaurentCount_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBoundaryWinding.firstJet_filteredLaurentCount_odd

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_firstJet_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_firstJet_count

/-- info: 'JainFirst.UREG.exists_eqOn_translate_of_twoMap_slice_containment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.UREG.exists_eqOn_translate_of_twoMap_slice_containment

/-- info: 'JainFirst.UREG.subset_closure_no_free_reversal_partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.UREG.subset_closure_no_free_reversal_partner

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_linearEnergy_arc_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_linearEnergy_arc_classification

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_lowEnergy_isolated_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_lowEnergy_isolated_counts

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_fourChord_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_fourChord_classification

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_stationary_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_stationary_isOpen

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_filtered_native_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_filtered_native_counts

/-- info: 'JainFirst.Pairwise.GraphCoefficients.exists_scaledTrine_graph_filtered_matrix_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.exists_scaledTrine_graph_filtered_matrix_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_product_energy_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_product_energy_spectrum

/-- info: 'JainFirst.Floer.Strip.tendsto_integral_symplecticArea_difference_rectangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.tendsto_integral_symplecticArea_difference_rectangles

/-- info: 'JainFirst.Pairwise.TrineAmbient.prescribedStrip_tendsto_integral_symplecticArea_any_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.prescribedStrip_tendsto_integral_symplecticArea_any_ends

/-- info: 'JainFirst.Pairwise.GraphCoefficients.insertRep_vertex_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.insertRep_vertex_map

/-- info: 'JainFirst.Pairwise.GraphCoefficients.stageModuliWeight_insertModuli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.stageModuliWeight_insertModuli

/-- info: 'JainFirst.Pairwise.GraphTrace.completedLocalTrace_isLagrangianEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.completedLocalTrace_isLagrangianEmbedding

/-- info: 'JainFirst.Pairwise.GraphTrace.completedLocalTrace_outgoing_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.completedLocalTrace_outgoing_horizontal

/-- info: 'JainFirst.Pairwise.GraphTrace.canonicalNativeTraceCoreHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.canonicalNativeTraceCoreHomeomorph

/-- info: 'JainFirst.Pairwise.GraphTrace.nativeTraceCoreTorusEnd_homologyOne_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.nativeTraceCoreTorusEnd_homologyOne_surjective

/-- info: 'JainFirst.Floer.Strip.exists_energy_controlled_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.exists_energy_controlled_cuts

/-- info: 'JainFirst.Floer.exists_integral_native_chartSlice_speedSq_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_integral_native_chartSlice_speedSq_bound

/-- info: 'JainFirst.tendsto_integral_stripChartCap_zero_of_radius_speedSq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.tendsto_integral_stripChartCap_zero_of_radius_speedSq

/-- info: 'JainFirst.Floer.Strip.exists_vanishing_end_chartCaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.exists_vanishing_end_chartCaps

/-- info: 'JainFirst.Floer.Strip.exists_paired_perturbation_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.exists_paired_perturbation_window

/-- info: 'JainFirst.Floer.StripAntiSymmetry.ofOddHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.StripAntiSymmetry.ofOddHamiltonian

/-- info: 'JainFirst.Floer.StripAntiSymmetry.strip_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.StripAntiSymmetry.strip_energy

/-- info: 'JainFirst.Floer.StripAntiSymmetry.stripModuliHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.StripAntiSymmetry.stripModuliHomeomorph

/-- info: 'JainFirst.Pairwise.WindingDeformation.linearMatrix_referenceGauge_of_entry_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.WindingDeformation.linearMatrix_referenceGauge_of_entry_zero

/-- info: 'JainFirst.Pairwise.NativeBoundaryWinding.filteredOddCount_reference_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBoundaryWinding.filteredOddCount_reference_independent

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_native_firstJet_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_scaledTrine_native_firstJet_count

/-- info: 'JainFirst.Pairwise.GraphTrace.nativeTraceCollaredMap_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.nativeTraceCollaredMap_isClosedEmbedding

/-- info: 'JainFirst.Pairwise.GraphTrace.nativeTraceCollaredDeformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.nativeTraceCollaredDeformation

/-- info: 'JainFirst.Pairwise.GraphTrace.nativeTraceCollaredTorusEnd_homologyOne_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.nativeTraceCollaredTorusEnd_homologyOne_surjective

/-- info: 'JainFirst.Pairwise.GraphTrace.nativeTraceCollaredPairMap_homologyTwo_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.nativeTraceCollaredPairMap_homologyTwo_surjective

/-- info: 'JainFirst.Pairwise.GraphTrace.nativeTraceCollaredCharacters_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.nativeTraceCollaredCharacters_ext

/-- info: 'JainFirst.Floer.Strip.compactStripClass_eq_nativeClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.compactStripClass_eq_nativeClass

/-- info: 'JainFirst.Floer.Strip.exists_capped_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.exists_capped_representatives

/-- info: 'JainFirst.Floer.Strip.integral_density_eq_area_add_hamiltonian_full_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.integral_density_eq_area_add_hamiltonian_full_window

/-- info: 'JainFirst.Floer.Strip.tendsto_integral_symplecticArea_full_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.tendsto_integral_symplecticArea_full_windows

/-- info: 'JainFirst.Floer.Strip.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.Strip.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian

/-- info: 'JainFirst.StripCompactness.labelledHom_sub_eq_of_same_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripCompactness.labelledHom_sub_eq_of_same_boundary

/-- info: 'JainFirst.Native.StripAnalysis.maslovIndex_unitaryFrameMaslovLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.maslovIndex_unitaryFrameMaslovLoop

/-- info: 'JainFirst.Native.StripAnalysis.maslovIndex_stripRelativeFrameMaslovLoop_of_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.maslovIndex_stripRelativeFrameMaslovLoop_of_phase

/-- info: 'JainFirst.Floer.exists_compatible_anti_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_compatible_anti_extension

/-- info: 'JainFirst.Floer.sphereAntipode_antiForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.sphereAntipode_antiForm

/-- info: 'JainFirst.Floer.triangleProductStructure_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.triangleProductStructure_antipode

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_antipodalStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_antipodalStructure

/-- info: 'JainFirst.Pairwise.TrineAmbient.antipodalData_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.antipodalData_reversal

/-- info: 'JainFirst.Pairwise.TrineAmbient.scaledAntipodalData_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.scaledAntipodalData_reversal

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_antipodal_native_firstJet_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_antipodal_native_firstJet_count

/-- info: 'JainFirst.Pairwise.GraphTrace.closedOutgoingCircleTraceDeformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.closedOutgoingCircleTraceDeformation

/-- info: 'JainFirst.Pairwise.GraphTrace.closedIncomingCircleTraceDeformation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.closedIncomingCircleTraceDeformation

/-- info: 'JainFirst.Pairwise.GraphTrace.closedTrimmedCircleTraceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.closedTrimmedCircleTraceEquiv

/-- info: 'JainFirst.Pairwise.GraphTrace.closedTrimmedCircleTraceEquiv_invFun_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphTrace.closedTrimmedCircleTraceEquiv_invFun_val

/-- info: 'JainFirst.Native.StripAnalysis.degree_stripRelativeSquaredDeterminantLoop_eq_of_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.degree_stripRelativeSquaredDeterminantLoop_eq_of_planes

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_difference_eq_squaredDeterminant_degree_of_halfTurns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_difference_eq_squaredDeterminant_degree_of_halfTurns

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_difference_stripPair_of_vanishing_potentials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_difference_stripPair_of_vanishing_potentials

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_commonChordModels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_commonChordModels

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_actualDerivativeIndexChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_actualDerivativeIndexChart

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_integerIndexDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_integerIndexDifference

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripComplexGaugeCompactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripComplexGaugeCompactification

/-- info: 'JainFirst.Native.StripAnalysis.degree_eq_of_relative_square_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.degree_eq_of_relative_square_gauge

/-- info: 'JainFirst.Native.StripAnalysis.exists_unfrozen_stripRelativeLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_unfrozen_stripRelativeLoop

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_unfrozenIntegerIndexDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_unfrozenIntegerIndexDifference

/-- info: 'JainFirst.closedDeterminantMaslov_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.closedDeterminantMaslov_disc

/-- info: 'JainFirst.connecting_orientedSquareRelativeClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.connecting_orientedSquareRelativeClass

/-- info: 'JainFirst.closedLabelledThomWinding_signedSquare_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.closedLabelledThomWinding_signedSquare_difference

/-- info: 'JainFirst.closedLabelledThomWinding_eq_relativeComplexFrameDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.closedLabelledThomWinding_eq_relativeComplexFrameDegree

/-- info: 'JainFirst.closedLabelledThomWinding_eq_relativeComplexFrameDegree_of_dense_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.closedLabelledThomWinding_eq_relativeComplexFrameDegree_of_dense_planes

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialCommonDeterminantFrames_eq_on_end_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialCommonDeterminantFrames_eq_on_end_faces

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_canonicalIntegerIndexDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_canonicalIntegerIndexDifference

/-- info: 'JainFirst.complexLineSectionWinding_pair_eq_of_determinantRays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.complexLineSectionWinding_pair_eq_of_determinantRays

/-- info: 'JainFirst.equatorTorusRelativeHom_eq_maslov_of_hemispheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.equatorTorusRelativeHom_eq_maslov_of_hemispheres

/-- info: 'JainFirst.maslovIndex_equatorTorusHemisphereTangentLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.maslovIndex_equatorTorusHemisphereTangentLoop

/-- info: 'JainFirst.Native.Slice.Block.lowerTangentDeterminantSection_winding_eq_maslov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.lowerTangentDeterminantSection_winding_eq_maslov

/-- info: 'JainFirst.Native.Slice.Block.upperTangentDeterminantSection_winding_eq_maslov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.upperTangentDeterminantSection_winding_eq_maslov

/-- info: 'JainFirst.Native.Slice.Block.blockClosedThomMaslov_eq_blockClosedDeterminantMaslov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.blockClosedThomMaslov_eq_blockClosedDeterminantMaslov

/-- info: 'JainFirst.Native.Slice.Block.block_classArea_eq_pi_mul_closedDeterminantMaslov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.block_classArea_eq_pi_mul_closedDeterminantMaslov

/-- info: 'JainFirst.Native.Slice.Block.block_strip_energy_sub_eq_pi_mul_closedDeterminantMaslov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.Slice.Block.block_strip_energy_sub_eq_pi_mul_closedDeterminantMaslov

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineLabel_isManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineLabel_isManifold

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineLabel_isSmoothEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineLabel_isSmoothEmbedding

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineLabel_mpullback_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineLabel_mpullback_eq_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineEndpointChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineEndpointChart

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineNativeClassArea_eq_energy_sub_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineNativeClassArea_eq_energy_sub_hamiltonian

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineArcSectionChart_core_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineArcSectionChart_core_residual

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineArcLinearization_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineArcLinearization_regular
