module

public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip

/-! Literal derivative and first-jet readouts of the normalized graph
product model; an inactive constant factor can be read in its unweighted
completion by the genuine positive bounded weight inclusion. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal
open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)
open JainFirst.Pairwise.OrdinaryStageBase

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => (U₂ × (U₂ × U₂))

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The state and derivative of each genuine local factor are obtained
by exactly the same normalization on the graph zeroth and residual
slots, including the original radius. -/
theorem normalizedGraph_value_factor
    (x : StripW1p δ (baseStripPlanes G φ P) p) (v : V) :
    baseStripNormalizedTarget G φ r hr p
      (stripGrowingValueL δ (baseStripPlanes G φ P) p x) v =
    stripGrowingValueL δ (P v) p (baseStripNormalizedSource G φ r hr δ P p x v) := by
  apply Lp.ext
  filter_upwards [
    baseStripNormalizedTarget_ae G φ r hr p (stripGrowingValueL δ (baseStripPlanes G φ P) p x) v,
    baseStripNormalizedSource_ae G φ r hr δ P p x v,
    stripGrowingValueL_ae δ (baseStripPlanes G φ P) p x,
    stripGrowingValueL_ae δ (P v) p (baseStripNormalizedSource G φ r hr δ P p x v)]
    with z h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄,h₂]

/-- At each factor the complete off-shell normalized graph derivative
reads the actual local derivative on the projected native jets. -/
theorem normalizedGraph_derivative_factor
    (D : ∀ v, StripW1p δ (P v) p →L[ℝ] StripLp (E := Z) p)
    (x : StripW1p δ (baseStripPlanes G φ P) p) (v : V) :
    baseStripNormalizedTarget G φ r hr p
      (baseStripNormalizedDerivative G φ r hr δ P p D x) v =
    D v (baseStripNormalizedSource G φ r hr δ P p x v) := by
  change baseStripNormalizedTarget G φ r hr p
    ((baseStripNormalizedTarget G φ r hr p).symm
      (fun i ↦ D i (baseStripNormalizedSource G φ r hr δ P p x i))) v = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

section Stationary

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (B : Bool → ℝ → Submodule ℝ F) (hinc : |(0 : ℝ)| ≤ δ - 0)


/-- The target inclusion forgets positive weight without forgetting any
physical residual or zeroth-slot value. -/
theorem zeroWeight_target_injective :
    Injective (stripDirectionalTarget (E := F) δ 0 0 hinc p) := by
  intro x y he
  apply Lp.ext
  filter_upwards [stripDirectionalTarget_ae δ 0 0 hinc p x,
    stripDirectionalTarget_ae δ 0 0 hinc p y] with z hx hy
  have hc := congrArg (fun q : StripLp (E := F) p ↦ q z) he
  rw [hx,hy] at hc
  have hn : stripDirectionalRatio δ 0 0 z ≠ 0 := (Real.exp_pos _).ne'
  have := congrArg (fun q : F ↦ (stripDirectionalRatio δ 0 0 z)⁻¹ • q) hc
  simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using this

/-- The zeroth slot in the honest inactive trace completion at weight
zero is exactly the same forgetting map on the original weighted slot. -/
theorem zeroWeight_value_of_weighted (x : StripW1p δ B p) :
    stripGrowingValueL 0 B p (stripDirectionalSource δ 0 0 hinc B p x) =
    stripDirectionalTarget δ 0 0 hinc p (stripGrowingValueL δ B p x) := by
  apply Lp.ext
  filter_upwards [stripGrowingValueL_ae 0 B p (stripDirectionalSource δ 0 0 hinc B p x),
    stripDirectionalSource_ae δ 0 0 hinc B p x,
    stripDirectionalTarget_ae δ 0 0 hinc p (stripGrowingValueL δ B p x),
    stripGrowingValueL_ae δ B p x] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  rfl

/-- The exact zero-slope weight inclusion intertwines the canonical
stationary principal operators at the two weights. In particular it
does not replace the original weighted exterior derivative. -/
theorem zeroWeight_stationary_derivative_of_weighted
    (Q : Bool → Submodule ℝ F) (J : F →L[ℝ] F)
    (x : StripW1p δ (fun side _ ↦ Q side) p) :
    stripConstantPrincipal J 0 (fun side _ ↦ Q side) p
      (stripDirectionalSource δ 0 0 hinc (fun side _ ↦ Q side) p x) =
    stripDirectionalTarget δ 0 0 hinc p
      (stripConstantPrincipal J δ (fun side _ ↦ Q side) p x) := by
  have h := stripJetOperator_directional δ 0 0 hinc (fun side _ ↦ Q side) p
    (constantStripJetSymbol J) (by
      filter_upwards [constantStripJetSymbol_ae J] with z hz v
      rw [hz]
      simp)
  have hZero : stripDirectionalSymbol (constantStripJetSymbol J) 0 = constantStripJetSymbol J := by
    apply Lp.ext
    filter_upwards [stripDirectionalSymbol_ae (constantStripJetSymbol J) 0] with z hz
    apply ContinuousLinearMap.ext
    intro v
    rw [hz,zero_smul,sub_zero]
  rw [hZero,stripJetOperator_constantStripJetSymbol,stripJetOperator_constantStripJetSymbol] at h
  exact DFunLike.congr_fun h x

end Stationary

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.normalizedGraph_value_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.normalizedGraph_value_factor

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.normalizedGraph_derivative_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.normalizedGraph_derivative_factor

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.zeroWeight_target_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.zeroWeight_target_injective

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.zeroWeight_value_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.zeroWeight_value_of_weighted

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.zeroWeight_stationary_derivative_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.zeroWeight_stationary_derivative_of_weighted
