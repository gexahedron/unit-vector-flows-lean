module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.Main

/-!
# Audit of package L (`FramedFibreLipschitz`)

Every public theorem of the package uses only the standard axioms, and the frozen statement
`FramedFibreLipschitz` of `Interfaces.lean` is proved with no further hypothesis.
-/

namespace JainFirst.Unconditional.StageGluing.Nonlinear

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.framedFibreLipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms framedFibreLipschitz

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.background_mem_frameClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.background_mem_frameClass

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.exists_frameClass_fibre_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.exists_frameClass_fibre_lipschitz

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.isCompact_frameClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.isCompact_frameClass

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.isClosed_frameClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.isClosed_frameClass

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.frameClass_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.frameClass_subset

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.frameClass_center_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.frameClass_center_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.paramFiberDerivative_zero_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.paramFiberDerivative_zero_injective

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.paramAmbient_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.paramAmbient_zero_mem

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.paramFiberDerivative_zero_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.paramFiberDerivative_zero_apply

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.mixedStageBlendedAxes_cross_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.mixedStageBlendedAxes_cross_raw

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.principal_eq_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.principal_eq_param

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.zerothResidual_eq_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.zerothResidual_eq_param

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.fiberHadamardFactor_zerothResidual_eq_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.fiberHadamardFactor_zerothResidual_eq_param

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.coreDirection_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.coreDirection_norm

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.coreDirection_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.coreDirection_orthogonal

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.contDiffOn_paramPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.contDiffOn_paramPrincipal

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.contDiffOn_paramZerothResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Lipschitz.contDiffOn_paramZerothResidual

/-- The frozen package statement, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : FramedFibreLipschitz G φ :=
  framedFibreLipschitz G φ

end JainFirst.Unconditional.StageGluing.Nonlinear
