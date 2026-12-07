module

public import JainFirst.Unconditional.DiscRightInverse.Selection

/-!
# Audit of part 2 of the lane `disc_right_inverse` (base stage `∅` and local trine datum `S`, D8)

* Enforced axiom guards (`#guard_msgs`) for EVERY public declaration of the part-2 modules
  `EndpointChart`, `TrineDisc`, `NodalRegular`, `BaseNodal`, `TrineNodal`, `Selection` (Agent D) and
  `NodeEvaluationGeneral`, `BaseStrip`, `TrineStrip` (Agent S). The list was generated from the
  environment (all constants of these modules except private, auxiliary `_proof_`/`match_` and
  structure-auxiliary ones): only `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.DiscRightInverse

set_option autoImplicit false

/-! ## Axiom guards -/

/-! ### `EndpointChart.lean` -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.U

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.boundary_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.boundary_tangent

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.centre

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.centre_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.centre_embedding

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.core

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.core_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.core_dense

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.core_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.core_subset

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation_hasFDerivAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation_injective_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation_injective_ker

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation_kernel_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation_kernel_onto

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.discEvaluation_reading

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.evaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.evaluation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.evaluation_zero

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.fixed_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.fixed_fredholm

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.fixed_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.fixed_index

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.fixed_orbit₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.fixed_orbit₀

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.fixed_orbit₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.fixed_orbit₁

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.frame

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.frame_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.frame_bounds

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.hasFDerivAt_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.hasFDerivAt_evaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.hasFDerivAt_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.hasFDerivAt_residual

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.kernel_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.kernel_onto

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.lift

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.map

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.map_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.map_zero

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.one_mem_closedDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.one_mem_closedDisc

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.open_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.open_U

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator_hasFDerivAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator_index

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator_isFredholm

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.operator_surjective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.orbit₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.orbit₀

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.orbit₀_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.orbit₀_physical

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.orbit₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.orbit₁

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.orbit₁_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.orbit₁_physical

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.physical

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.planes

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.quotientChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.quotientChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.residual

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.residual_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.residual_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.residual_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.residual_zero

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.slice

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.sliced_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.sliced_fredholm

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.sliced_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.sliced_index

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.sliced_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.sliced_surjective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.slice₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.slice₀

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.slice₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.slice₁

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.state_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.state_variation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.tube

/-- info: 'JainFirst.Unconditional.DiscRightInverse.EndpointChartData.zero_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.EndpointChartData.zero_core

/-- info: 'JainFirst.Unconditional.DiscRightInverse.discEndpointChart_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.discEndpointChart_iff

/-- info: 'JainFirst.Unconditional.DiscRightInverse.eq_zero_of_kernel_of_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.eq_zero_of_kernel_of_index

/-- info: 'JainFirst.Unconditional.DiscRightInverse.hasFDerivAt_comp_subtypeL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.hasFDerivAt_comp_subtypeL

/-- info: 'JainFirst.Unconditional.DiscRightInverse.hasFDerivAt_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.hasFDerivAt_line


/-! ### `TrineDisc.lean` -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.centre_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.centre_embedding

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.centre_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.centre_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.data

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.disc

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.discEvaluation_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.discEvaluation_reading

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.disc_value_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.disc_value_mark

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.mark

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.quotient

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_trineFaceChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_trineFaceChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineArcBrane_mfderiv_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineArcBrane_mfderiv_injective


/-! ### `NodeEvaluationGeneral.lean` -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.centre

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.centre_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.centre_mem

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.chart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.derivative

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.endpoint_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.endpoint_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.endpoint_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.endpoint_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.fredholm

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.hasFDerivAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.index_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.index_eq_zero

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.injective_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.injective_derivative

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.inverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.inverse_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.isInvertible

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.lowerNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.lowerNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.map_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.map_centre

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.onto

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.realized

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.section_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.section_centre

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.stationary_endpoint_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.stationary_endpoint_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.stationary_endpoint_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.stationary_endpoint_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.upperNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.upperNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneReading

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneReading_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneReading_eq

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneReading_eq_mfderiv_extChartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneReading_eq_mfderiv_extChartAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneReading_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneReading_tangent

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneTangentLeftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneTangentLeftInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneTangentLeftInverse.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneTangentLeftInverse.congr_simp

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneTangentLeftInverse_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneTangentLeftInverse_apply

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneTangentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneTangentMap

/-- info: 'JainFirst.Unconditional.DiscRightInverse.chartNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.chartNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.chartNodeEvaluation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.chartNodeEvaluation_apply

/-- info: 'JainFirst.Unconditional.DiscRightInverse.chordStationaryStrip_not_nonstationary'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.chordStationaryStrip_not_nonstationary'

/-- info: 'JainFirst.Unconditional.DiscRightInverse.existsUnique_basePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.existsUnique_basePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.ext_of_jetGenerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.ext_of_jetGenerators

/-- info: 'JainFirst.Unconditional.DiscRightInverse.injective_braneTangentMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.injective_braneTangentMap

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_eq_mfderiv_extChartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_eq_mfderiv_extChartAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerChartNodeEvaluation_variation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nodeEvaluationGeneralExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nodeEvaluationGeneralExponentInst

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_stationaryRegularChart_of_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_stationaryRegularChart_of_acceptance

/-- info: 'JainFirst.Unconditional.DiscRightInverse.norm_chartNodeEvaluation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.norm_chartNodeEvaluation_le

/-- info: 'JainFirst.Unconditional.DiscRightInverse.norm_stripPointValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.norm_stripPointValue_le

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripMap_chordStationaryStrip_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripMap_chordStationaryStrip_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripMap_chordStationaryStrip_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripMap_chordStationaryStrip_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripPointValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripPointValue

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripPointValue_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripPointValue_apply

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripPointValue_mem_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripPointValue_mem_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripPointValue_mem_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripPointValue_mem_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripPointValue_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripPointValue_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripValueReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripValueReader

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripValueReader_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripValueReader_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_eq_mfderiv_extChartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_eq_mfderiv_extChartAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperChartNodeEvaluation_variation


/-! ### `BaseStrip.lean` -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseStationaryChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseStationaryChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseStationaryChart_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseStationaryChart_centre

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseStationaryChart_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseStationaryChart_chart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseStationary_endpoint_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseStationary_endpoint_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseStationary_endpoint_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseStationary_endpoint_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseStationary_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseStationary_isInvertible

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseStripExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseStripExponentInst

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseStripInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseStripInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseStripInverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseStripInverse_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerBaseNodeEvaluation_variation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperBaseNodeEvaluation_variation


/-! ### `TrineStrip.lean` -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.existsUnique_lowerTrineBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.existsUnique_lowerTrineBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.existsUnique_upperTrineBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.existsUnique_upperTrineBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerTrineNodeEvaluation_variation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_trineStationaryChart_of_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_trineStationaryChart_of_packet

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineArcBrane_valid_of_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineArcBrane_valid_of_acceptance

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineStationaryChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineStationaryChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineStationary_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineStationary_isInvertible

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineStripExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineStripExponentInst

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineStripInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineStripInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineStripInverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineStripInverse_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperTrineNodeEvaluation_variation


/-! ### `NodalRegular.lean` -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.isomorphism_regularChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.isomorphism_regularChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.lowerNodeEvaluation_unique_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.lowerNodeEvaluation_unique_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.upperNodeEvaluation_unique_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.StationaryRegularChart.upperNodeEvaluation_unique_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_nodalInverseData_regularChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_nodalInverseData_regularChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.matched_injective_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.matched_injective_of_eq_zero

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nodalRegularExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nodalRegularExponentInst


/-! ### `BaseNodal.lean` -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.centre_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.centre_embedding

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.disc

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.matchedOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.matchedOperator

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.matched_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.matched_bijective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodal

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation_canonical_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation_canonical_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation_canonical_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation_canonical_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation_unique_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation_unique_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation_unique_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.nodeEvaluation_unique_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.stripInverse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.BaseNodalFaceInverse.stripInverse_eq

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_eq_zero_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_eq_zero_ker

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_baseNodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_baseNodalFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseFaceNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseFaceNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseNodalExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseNodalExponentInst

/-- info: 'JainFirst.Unconditional.DiscRightInverse.baseNodalSubmoduleNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.baseNodalSubmoduleNormedSpace

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_fixed_charts_common_bound_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_fixed_charts_common_bound_base

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_baseNodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_baseNodalFaceInverse


/-! ### `TrineNodal.lean` -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.exists_trineNodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.exists_trineNodalFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.centre_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.centre_embedding

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.centre_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.centre_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.disc

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.matchedOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.matchedOperator

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.matched_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.matched_bijective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.nodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.nodal

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.nodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.nodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.nodeEvaluation_unique_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.nodeEvaluation_unique_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.nodeEvaluation_unique_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.nodeEvaluation_unique_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.stripInverse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineNodalFaceInverse.stripInverse_eq

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_fixed_charts_common_bound_trine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_fixed_charts_common_bound_trine

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_fixed_charts_common_bound_trine_of_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_fixed_charts_common_bound_trine_of_scale

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_trineNodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_trineNodalFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineFaceNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineFaceNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineNodalExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineNodalExponentInst


/-! ### `Selection.lean` -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.selectedWeightOrder_nodalInverses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.selectedWeightOrder_nodalInverses

/-- info: 'JainFirst.Unconditional.DiscRightInverse.selectionExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.selectionExponentInst

end JainFirst.Unconditional.DiscRightInverse
