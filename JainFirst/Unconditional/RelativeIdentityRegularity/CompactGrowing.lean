module

public import JainFirst.Native.StripAnalysis.StripDirectionalRetainedIndex
public import JainFirst.Native.StripAnalysis.StripUnweightedSurjectivity
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix

/-!
# Invertibility at the retained growing weight

Injectivity descends to the unweighted operator. The index is constant
along the full closed interval of signed directional slopes.
-/

@[expose] public noncomputable section

open Function MeasureTheory Filter Set
open scoped ENNReal

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Native.Slice.Block JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : Bool → ℝ → Submodule ℝ E) {δ : ℝ}

/-- Forgetting the weight preserves all three raw slots up to multiplication
by a scalar which is everywhere positive. -/
theorem forget_weight_injective (hδ : 0 ≤ δ) :
    Injective (stripForgetWeightSource δ hδ P 4) := by
  intro x y he
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [stripForgetWeightSource_ae δ hδ P 4 x,
    stripForgetWeightSource_ae δ hδ P 4 y] with z hx hy
  rw [he] at hx
  exact smul_right_injective _ (Real.exp_ne_zero _) (hx.symm.trans hy)

/-- The compact stationary problem uses exactly the positive weight
already selected for its two ends. -/
theorem invertible_growing_of_directional_interval
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (M : Lp ((E × E × E) →L[ℝ] E) ∞ ν) (hδ : 0 ≤ δ)
    (hM : ∀ᵐ z ∂ν, ∀ v : E, M z (0,v,0) = v)
    (hInv : ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsInvertible) :
    (stripJetOperator δ P 4 M).IsInvertible := by
  let : CompleteSpace (StripW1p δ P 4) := Submodule.topologicalClosure.completeSpace _
  have hDir (a : ℝ) (ha : |a| ≤ δ) :
      (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsFredholm ∧
        ∃ Q : StripLp (E := E) 4 →L[ℝ] StripW1p 0 P 4,
          (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).comp Q =
            ContinuousLinearMap.id ℝ (StripLp (E := E) 4) := by
    obtain ⟨e,he⟩ := hInv a ha
    rw [← he]
    refine ⟨e.isFredholm,e.symm.toContinuousLinearMap,?_⟩
    exact ContinuousLinearMap.ext (fun y ↦ e.apply_symm_apply y)
  have hF := stripGrowing_isFredholm_of_full_slope_interval P M hδ hM hDir hδ le_rfl
  have hShift : stripDirectionalSymbol M 0 = M := by
    apply Lp.ext
    filter_upwards [stripDirectionalSymbol_ae M 0] with z hz
    apply ContinuousLinearMap.ext
    intro q
    simpa only [zero_smul, sub_zero] using hz q
  have h0 := hInv 0 (by simpa only [abs_zero] using hδ)
  rw [hShift] at h0
  obtain ⟨e,he⟩ := h0
  have hBij : Bijective (stripJetOperator 0 P 4 M) := by
    rw [← he]
    exact e.bijective
  refine hF.isInvertible_of_injective_of_index_eq_zero ?_ ?_
  · intro x y hxy
    apply forget_weight_injective P hδ
    apply hBij.injective
    have hc := stripJetOperator_forgetWeight δ hδ P 4 M
    exact (DFunLike.congr_fun hc x).trans
      ((congrArg (stripForgetWeightTarget δ hδ 4) hxy).trans
        (DFunLike.congr_fun hc y).symm)
  · have hIndex := directional_index_eq_growing_of_full_slope_interval P M hδ hM hDir
      0 (by simpa only [abs_zero] using hδ)
    rw [hShift] at hIndex
    exact hIndex.symm.trans (ContinuousLinearMap.index_eq_zero_of_bijective _ hBij)

end JainFirst.Unconditional.RelativeIdentityRegularity
