module

public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual

/-! Uniform frame bounds in the physical normalized graph chart. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer GraphCoefficients JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
open JainFirst.Unconditional.PSS TrineReindex NativeTorusWeights TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Square" => ChordInterval × ChordInterval
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable (r : V → ℝ) (hr : ∀ v, 0 < r v)
  (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "A" => baseStripNormalizedFibre G φ r hr
local notation "READ" => vertexEndReadEquiv G φ
local notation "X" => StripW1p δ (baseStripPlanes G φ P) p
local notation "X₀" v:max => StripW1p δ (P v) p
local notation "SRC" => baseStripNormalizedSource G φ r hr δ P p

/-- Uniform two-sided bounds pass from finitely many local frames to the
actual normalized graph frame, with its original supremum norm. -/
theorem baseStripNormalizedFrame_bounds
    (f : ∀ v, X₀ v → C(Square,TrineProduct))
    (F : ∀ v (x : X₀ v) (z : ℝ × ℝ), TangentSpace I₃ (stripMap (f v x) z) ≃L[ℝ] Z)
    (U : ∀ v, Set (X₀ v)) (S : Set (ℝ × ℝ))
    (h : ∀ v, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U v, ∀ z ∈ S, ∀ u :
      TangentSpace I₃ (stripMap (f v x) z),
        ‖F v x z u‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (f v x) z) u‖ ∧
        ‖tangentSpaceCastModel I₃ (stripMap (f v x) z) u‖ ≤ C * ‖F v x z u‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ baseStripNormalizedRegion G φ r hr δ P p U,
      ∀ z ∈ S, ∀ w : TangentSpace Iₛ (stripMap (baseStripNormalizedMap G φ r hr δ P p f x) z),
        ‖baseStripNormalizedFrame G φ r hr δ P p f F x z w‖ ≤
          C * ‖tangentSpaceCastModel Iₛ (stripMap (baseStripNormalizedMap G φ r hr δ P p f x) z) w‖ ∧
        ‖tangentSpaceCastModel Iₛ (stripMap (baseStripNormalizedMap G φ r hr δ P p f x) z) w‖ ≤
          C * ‖baseStripNormalizedFrame G φ r hr δ P p f F x z w‖ := by
  classical
  choose c hc hF using h
  let M := 1 + ∑ v, c v
  have hM : 0 < M := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun v _ ↦ (hc v).le)
    dsimp [M]
    linarith
  have hcM (v : V) : c v ≤ M := by
    have hcv := Finset.single_le_sum (f := c) (fun i _ ↦ (hc i).le) (Finset.mem_univ v)
    dsimp [M]
    linarith
  let R : W ≃L[ℝ] (V → Z) := READ
  let B : W ≃L[ℝ] (V → Z) := A
  let a := ‖B.symm.toContinuousLinearMap‖ * M * ‖R.toContinuousLinearMap‖
  let b := ‖R.symm.toContinuousLinearMap‖ * M * ‖B.toContinuousLinearMap‖
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨1 + a + b, by linarith, ?_⟩
  intro x hx z hz w
  let K : (V → Z) ≃L[ℝ] (V → Z) :=
    ContinuousLinearEquiv.piCongrRight (fun v ↦ F v ((SRC) x v) z)
  have hK (q : V → Z) : ‖K q‖ ≤ M * ‖q‖ ∧ ‖q‖ ≤ M * ‖K q‖ := by
    constructor
    · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM.le (norm_nonneg _))).mpr
      intro v
      have hv : ‖K q v‖ ≤ c v * ‖q v‖ :=
        (hF v _ (hx v (mem_univ v)) z hz (q v)).1
      exact hv.trans (mul_le_mul (hcM v) (norm_le_pi_norm q v) (norm_nonneg _) hM.le)
    · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM.le (norm_nonneg _))).mpr
      intro v
      have hv : ‖q v‖ ≤ c v * ‖K q v‖ :=
        (hF v _ (hx v (mem_univ v)) z hz (q v)).2
      exact hv.trans (mul_le_mul (hcM v) (norm_le_pi_norm (K q) v) (norm_nonneg _) hM.le)
  let ww : W := w
  let y : W := B.symm (K (R ww))
  have hy : B y = K (R ww) := B.apply_symm_apply _
  change ‖y‖ ≤ (1 + a + b) * ‖ww‖ ∧ ‖ww‖ ≤ (1 + a + b) * ‖y‖
  constructor
  · calc
      ‖y‖ ≤ ‖B.symm.toContinuousLinearMap‖ * ‖K (R ww)‖ :=
        B.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖B.symm.toContinuousLinearMap‖ *
          (M * (‖R.toContinuousLinearMap‖ * ‖ww‖)) :=
        mul_le_mul_of_nonneg_left ((hK (R ww)).1.trans
          (mul_le_mul_of_nonneg_left (R.toContinuousLinearMap.le_opNorm ww) hM.le))
          (norm_nonneg _)
      _ = a * ‖ww‖ := by dsimp [a]; ring
      _ ≤ (1 + a + b) * ‖ww‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · calc
      ‖ww‖ ≤ ‖R.symm.toContinuousLinearMap‖ * ‖R ww‖ := by
        simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
          using R.symm.toContinuousLinearMap.le_opNorm (R ww)
      _ ≤ ‖R.symm.toContinuousLinearMap‖ *
          (M * (‖B.toContinuousLinearMap‖ * ‖y‖)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        refine (hK (R ww)).2.trans ?_
        rw [← hy]
        exact mul_le_mul_of_nonneg_left (B.toContinuousLinearMap.le_opNorm y) hM.le
      _ = b * ‖y‖ := by dsimp [b]; ring
      _ ≤ (1 + a + b) * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame_bounds
