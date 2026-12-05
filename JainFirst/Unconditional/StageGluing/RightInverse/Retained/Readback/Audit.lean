module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.Main
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Assembly

/-!
# Audit of package C1 (`ZerothReadbackWithResidual`)

Enforced three-axiom checks for every public theorem of `Readback/Chart.lean`, `Readback/Tube.lean`
and `Readback/Main.lean`, and `example`s showing that the frozen statement
`ZerothReadbackWithResidual G φ` is proved with no hypothesis and plugs into the published assembly
`retainedUniformRightInverse_of_readback`.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.fderiv_spatialChartCRResidual_in_frame_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Readback.fderiv_spatialChartCRResidual_in_frame_add

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.fderiv_spatialChartCRResidual_in_inverseFrame_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Readback.fderiv_spatialChartCRResidual_in_inverseFrame_add

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.fderiv_spatialStripCRResidual_eq_pullbackZerothOrder_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Readback.fderiv_spatialStripCRResidual_eq_pullbackZerothOrder_add

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.fderiv_geometricResidualInFrame_eq_pullback_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Readback.fderiv_geometricResidualInFrame_eq_pullback_add

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Readback.fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow_add

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Readback.fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint_add

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.zerothReadbackWithResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zerothReadbackWithResidual

/-- Package C1: the frozen statement holds for every graph and orientation, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ZerothReadbackWithResidual G φ :=
  zerothReadbackWithResidual G φ

/-- With C1 proved, the published assembly needs only X, D, B and the implication C1 ⇒ C2. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hX : ExteriorModelsExist G φ)
    (hD : ExteriorModelInverses G φ) (hB : ExteriorComparison G φ)
    (hC₂ : ZerothReadbackWithResidual G φ → MiddleComparison G φ) :
    RetainedUniformRightInverse G φ :=
  retainedUniformRightInverse_of_readback G φ hX hD hB (zerothReadbackWithResidual G φ) hC₂

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
