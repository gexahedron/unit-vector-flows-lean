module

public import JainFirst.Unconditional.DiscRightInverse.Carrier
public import JainFirst.Unconditional.DiscRightInverse.Agreement

/-!
# Audit of the lane `disc_right_inverse` (part D4)

* Enforced axiom guards (`#guard_msgs`) for EVERY public declaration of the lane modules
  `Abstract`, `Brane`, `DiscChart`, `DiscReading`, `Disc`, `NodeEvaluation` (Agent S),
  `NodalData`, `Nodal`, `Agreement`, `Carrier` (theorems, definitions, structures and their fields;
  the list was generated from the environment, all constants of these modules except compiler and
  structure-auxiliary ones): only `propext`, `Classical.choice`, `Quot.sound`.
* `example`s: the final theorems have exactly the stated hypotheses; the bound `inverseNorm` is the
  operator norm of the matched right inverse; the strip operator is literally the retained
  linearization and the node evaluation is Agent S's at the disc chart's base point.
-/

@[expose] public noncomputable section

open Function

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.NativeDiscFacePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

/-! ## Axiom guards -/

/-! ### `Abstract.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_kernel_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_kernel_lift

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_nodalPair_rightInverse_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_nodalPair_rightInverse_of_regular

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_rightInverse_of_surjective_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_rightInverse_of_surjective_isFredholm

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_subspace_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_subspace_lift

/-- info: 'JainFirst.Unconditional.DiscRightInverse.surjective_domRestrict_ker_of_kernel_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.surjective_domRestrict_ker_of_kernel_onto


/-! ### `Brane.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceBrane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceBrane

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceBrane_basePoint_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceBrane_basePoint_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceBrane_embedding_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceBrane_embedding_injective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceBrane_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceBrane_false

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceBrane_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceBrane_support

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceBrane_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceBrane_true


/-! ### `DiscChart.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.centre_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.centre_embedding

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.disc

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_eq_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_eq_fderiv

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_hasFDerivAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_kernel_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_kernel_onto

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_surjective_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_surjective_ker

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.disc_value_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.disc_value_mark

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.evaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_inverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.geometry

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.map_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.map_zero

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.mark

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.marked

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_apply

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_hasFDerivAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_index

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_isFredholm

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.operator_surjective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.planes

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.quotient

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.source

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.chart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.lift

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.lift_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.lift_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.rightInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.rightInverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceInverse.rightInverse_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.discChartSubmoduleNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.discChartSubmoduleNormedSpace


/-! ### `DiscReading.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_reading

/-- info: 'JainFirst.Unconditional.DiscRightInverse.discReadingSubmoduleNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.discReadingSubmoduleNormedSpace

/-- info: 'JainFirst.Unconditional.DiscRightInverse.one_mem_closedDisc'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.one_mem_closedDisc'


/-! ### `Disc.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.centre_embedding_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.centre_embedding_face

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_reading_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.discEvaluation_reading_face

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.toDiscEndpointChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.toDiscEndpointChart

/-- info: 'JainFirst.Unconditional.DiscRightInverse.discSubmoduleNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.discSubmoduleNormedSpace

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceBrane_isManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceBrane_isManifold

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceBrane_mdifferentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceBrane_mdifferentiableAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_discFaceChart_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_discFaceChart_face

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_discFaceChart_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_discFaceChart_stage

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_discFaceChart_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_discFaceChart_vertex

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_discFaceInverse_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_discFaceInverse_face


/-! ### `NodeEvaluation.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneChartReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneChartReading

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneChartReading_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneChartReading_eq

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneChartReading_eq_mfderiv_extChartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneChartReading_eq_mfderiv_extChartAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneChartReading_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneChartReading_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneDerivative

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneDerivative_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneDerivative_apply

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneDerivative_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneDerivative_reading

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneLeftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneLeftInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.braneLeftInverse_braneDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.braneLeftInverse_braneDerivative

/-- info: 'JainFirst.Unconditional.DiscRightInverse.eq_lowerBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.eq_lowerBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.eq_upperBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.eq_upperBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.existsUnique_lowerBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.existsUnique_lowerBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.existsUnique_upperBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.existsUnique_upperBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.fderiv_comp_stripInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.fderiv_comp_stripInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.frameInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.frameInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.injective_braneDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.injective_braneDerivative

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerBasePoint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerBasePoint_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_eq_mfderiv_extChartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_eq_mfderiv_extChartAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_variation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerNode_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerNode_tangent

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerPoint_mem

/-- info: 'JainFirst.Unconditional.DiscRightInverse.mem_of_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.mem_of_generators

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nodeEvaluationExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nodeEvaluationExponentInst

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nodeEvaluation_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nodeEvaluation_apply

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nodeEvaluation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nodeEvaluation_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.norm_nodeEvaluation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.norm_nodeEvaluation_le

/-- info: 'JainFirst.Unconditional.DiscRightInverse.norm_pointValue_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.norm_pointValue_le

/-- info: 'JainFirst.Unconditional.DiscRightInverse.pointValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.pointValue

/-- info: 'JainFirst.Unconditional.DiscRightInverse.pointValue_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.pointValue_apply

/-- info: 'JainFirst.Unconditional.DiscRightInverse.pointValue_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.pointValue_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stationarySection_endpoint_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stationarySection_endpoint_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stationarySection_endpoint_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stationarySection_endpoint_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stationarySection_lowerPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stationarySection_lowerPlane

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stationarySection_upperPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stationarySection_upperPlane

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripInverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripInverse_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperBasePoint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperBasePoint_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_eq_mfderiv_extChartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_eq_mfderiv_extChartAt

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_smooth

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_variation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperNode_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperNode_tangent

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperPoint_mem

/-- info: 'JainFirst.Unconditional.DiscRightInverse.value_mem_planes_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.value_mem_planes_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.value_mem_planes_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.value_mem_planes_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.vertexBrane_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.vertexBrane_valid


/-! ### `NodalData.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.bound

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.discInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.discInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.discInverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.discInverse_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverseNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverseNorm

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverseNorm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverseNorm_eq

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverseNorm_le_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverseNorm_le_bound

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverseNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverseNorm_nonneg

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_apply_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_apply_fst

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_apply_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_apply_snd

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_matching

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_norm

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.lift

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.lift_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.lift_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.matched

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.matched_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.matched_surjective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.mem_matching_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.mem_matching_iff

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.norm_inverse_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.norm_inverse_apply_le

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.stripInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.stripInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.stripInverse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.stripInverse_spec

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_nodalInverseData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_nodalInverseData

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_nodalInverseData_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_nodalInverseData_of


/-! ### `Nodal.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_nodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_nodalFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.centre_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.centre_embedding

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.disc

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.inverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.inverseNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.inverseNorm

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.inverseNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.inverseNorm_le

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator_comp_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator_comp_inverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator_surjective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.nodal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.nodal

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.nodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.nodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.discExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.discExponent

/-- info: 'JainFirst.Unconditional.DiscRightInverse.discExponent_fact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.discExponent_fact

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_faceStripInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_faceStripInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceStripSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceStripSection

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nodalStripExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nodalStripExponentInst

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nodalSubmoduleNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nodalSubmoduleNormedSpace

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_nodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_nodalFaceInverse


/-! ### `Agreement.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.discEvaluation_eq_nodeEvaluation_iff

/-- info: 'JainFirst.Unconditional.DiscRightInverse.agreementStripExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.agreementStripExponentInst

/-- info: 'JainFirst.Unconditional.DiscRightInverse.agreementSubmoduleNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.agreementSubmoduleNormedSpace

/-- info: 'JainFirst.Unconditional.DiscRightInverse.faceBrane_mfderiv_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.faceBrane_mfderiv_injective


/-! ### `Carrier.lean` -/
/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_common_bound_nodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_common_bound_nodalFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_common_nodalFaceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_common_nodalFaceInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_common_nodalFaceInverse_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_common_nodalFaceInverse_at


/-! ## Statements -/

section Statements

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

/-- The common bound over the complete finite face carrier: no hypothesis beyond the member, the
weight with `StageWeight`, `s ≠ ∅` and the nodes. -/
example (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) (node : OrdinaryFaceCarrier P s → ℝ) :
    ∃ (C : ℝ) (data : ∀ c : OrdinaryFaceCarrier P s,
        NodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 (node c)),
      0 ≤ C ∧ ∀ c, (data c).inverseNorm ≤ C :=
  exists_common_nodalFaceInverse G φ P hw hs node

/-- Every face of every proper stage has its nodal inverse, at every node. -/
example (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) (upper : Bool)
    (a : OrdinaryFaceFibre G φ P s z upper) (s₀ : ℝ) :
    Nonempty (NodalFaceInverse G φ P hw hs z upper a s₀) :=
  nonempty_nodalFaceInverse G φ P hw hs z upper a s₀

/-- The bundle's operators and evaluations are the actual ones: `D_strip` is the retained
linearization, `ev_node` is Agent S's node evaluation at the base point of the chosen disc chart,
`D_disc` and `ev_disc` are those of the chosen chart. -/
example (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)
    (a : OrdinaryFaceFibre G φ P s z false) (s₀ : ℝ)
    (N : NodalFaceInverse G φ P hw hs z false a s₀) :
    N.nodeEvaluation = lowerNodeEvaluation G φ P hw hs z s₀ N.disc.evaluation.centre ∧
      N.disc.operator =
        N.disc.marked.linearization.comp N.disc.marked.normalization.slice.ker.subtypeL ∧
      N.disc.discEvaluation = fderiv ℝ N.disc.evaluation.evaluation 0 :=
  ⟨rfl, rfl, N.disc.discEvaluation_eq_fderiv⟩

example (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s)
    (a : OrdinaryFaceFibre G φ P s z true) (s₀ : ℝ)
    (N : NodalFaceInverse G φ P hw hs z true a s₀) :
    N.nodeEvaluation = upperNodeEvaluation G φ P hw hs z s₀ N.disc.evaluation.centre :=
  rfl

end Statements

/-- The bound is the operator norm of the matched right inverse. -/
example {E F E' F' P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {D : E →L[ℝ] F} {D' : E' →L[ℝ] F'} {ev : E →L[ℝ] P} {ev' : E' →L[ℝ] P}
    (N : NodalInverseData D D' ev ev') : N.inverseNorm = ‖N.inverse‖ :=
  rfl

end JainFirst.Unconditional.DiscRightInverse
