module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Main
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Assembly

/-!
# Audit of package B (exterior comparison)

Enforced three-axiom checks for every public theorem (and the constructor
`patchComparisonOfAlign`) of `Retained/Comparison/`, and `example`s: the acceptance statement
`exteriorComparison : ExteriorComparison G φ` holds with no hypothesis, and it plugs into the frozen
assembly `retainedUniformRightInverse_of_readback`.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.tangentFromModel_alignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.tangentFromModel_alignment

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.direction_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.direction_apply

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.norm_direction_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.norm_direction_one

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.dartRawTangent_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.dartRawTangent_congr

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.norm_toLp_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.norm_toLp_mulVec

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.dartRawTangent_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.dartRawTangent_injective

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.transpose_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.transpose_mul_self

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.direction_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.direction_one

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.direction

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_apply_dart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_apply_dart

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_apply

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_symm_apply

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_le_one

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_symm_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.norm_symm_le_one

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.tangentFromModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.tangentFromModel

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.braneTangentAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.braneTangentAt_congr

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.mfderivToContinuousLinearEquiv_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.mfderivToContinuousLinearEquiv_congr

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.compactTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.compactTube

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.tube_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.tube_eventuallyEq

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.edgePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.edgePoint

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.edgeFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.edgeFrame

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.planes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.planes_iff

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.mapsTo_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.mapsTo_planes

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.mapsTo_planes_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.ShiftedOn.mapsTo_planes_symm

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.mem_coefficientDomain_of_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.mem_coefficientDomain_of_tube

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.completedSection_coefficients_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.completedSection_coefficients_eq_pair

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.sectionCoefficient_ae_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.sectionCoefficient_ae_eq_pair

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.coefficientSection_ae_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.coefficientSection_ae_eq_pair

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.completedSection_pairZeroth_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.completedSection_pairZeroth_differentiableAt

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.coefficient_conj_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.coefficient_conj_ae

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.exteriorDefect_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.exteriorDefect_ae

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.exterior_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.exterior_facts

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.patchComparisonOfAlign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.patchComparisonOfAlign

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.weight_le

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.shiftedOn_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.shiftedOn_left

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.shiftedOn_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.shiftedOn_right

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.nonempty_leftPatchComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.nonempty_leftPatchComparison

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.nonempty_rightPatchComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.nonempty_rightPatchComparison

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.exteriorComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.Retained.exteriorComparison

/-- **Acceptance statement of package B**, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExteriorComparison G φ :=
  exteriorComparison G φ

/-- Package B in the frozen assembly: the action follows from the remaining package statements. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hX : ExteriorModelsExist G φ) (hD : ExteriorModelInverses G φ)
    (hC₁ : ZerothReadbackWithResidual G φ)
    (hC₂ : ZerothReadbackWithResidual G φ → MiddleComparison G φ) :
    RetainedUniformRightInverse G φ :=
  retainedUniformRightInverse_of_readback G φ hX hD (exteriorComparison G φ) hC₁ hC₂

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
