module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhaseBound

/-!
# Uniform bounds for the original phase under varying fibre alignments

The physical test is fixed before the neck, while the original continuation
frame may change with the neck. A uniform operator bound for those fibre
alignments gives one bound for the same rescaled physical covector, on every
original weighted trace source. In particular every family of fibre
isometries has this bound, without a compactness or continuity premise.

The unscaled functional decays by the original two-ended exponential weight.
No phase, reference chart, boundary plane or source norm is changed here.
These are quantitative phase estimates, not a Floer-operator inverse.
-/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set
open scoped ENNReal

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "qDual" => ENNReal.ofReal (4 / 3)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ qDual) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (qDual).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Raw" => Lp (E × E × E) 4 ν

namespace InteriorPhaseTest

variable (K : InteriorPhaseTest E)

/-- A single bound works before the shift and before every fibre alignment
with the stated common operator bound. The test and weighted raw value
pairing are the original ones. -/
theorem exists_uniform_neckScaled_ambient_bound_of_norm_le
    (δ : ℝ) (hδ : 0 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ B > (0 : ℝ), ∀ (e : E ≃L[ℝ] E) (a : ℝ),
      ‖e.toContinuousLinearMap‖ ≤ L →
        ‖Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e‖ ≤ B := by
  obtain ⟨R, hR⟩ := K.compact.isCompact.isBounded.subset_closedBall (0 : Point)
  have hR₁ : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R := by
    intro w hw
    have hh := hR hw
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs] at hh
    exact (le_max_left _ _).trans hh
  let pair : Lp ℝ qDual ν →L[ℝ] (Lp ℝ 4 ν →L[ℝ] ℝ) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4
  let C := (‖pair‖ * (Real.exp (δ * R) * ‖K.cutoff_memLp.toLp K.cutoff‖)) *
    (‖K.covector‖ * L)
  refine ⟨C + 1, by dsimp [C]; positivity, ?_⟩
  intro e a he
  let read : Raw →L[ℝ] Lp ℝ 4 ν :=
    ((K.covector.comp e.toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ E (E × E))).compLpL 4 ν
  have hRead : ‖read‖ ≤ ‖K.covector‖ * L := by
    calc
      ‖read‖ ≤ ‖(K.covector.comp e.toContinuousLinearMap).comp
          (ContinuousLinearMap.fst ℝ E (E × E))‖ :=
        ContinuousLinearMap.norm_compLpL_le _
      _ ≤ ‖K.covector.comp e.toContinuousLinearMap‖ *
          ‖ContinuousLinearMap.fst ℝ E (E × E)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖K.covector‖ * ‖e.toContinuousLinearMap‖) * 1 :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _) (by positivity)
      _ ≤ ‖K.covector‖ * L := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he (norm_nonneg K.covector)
  rw [K.neckScaled_ambient_eq_pairing]
  change ‖(pair (K.neckScaledTest δ a)).comp read‖ ≤ C + 1
  calc
    _ ≤ ‖pair (K.neckScaledTest δ a)‖ * ‖read‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖pair‖ * (Real.exp (δ * R) * ‖K.cutoff_memLp.toLp K.cutoff‖)) *
        (‖K.covector‖ * L) :=
      mul_le_mul
        ((pair.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (K.norm_neckScaledTest_le δ hδ a R hR₁) (norm_nonneg _)))
        hRead (norm_nonneg _) (by positivity)
    _ = C := rfl
    _ ≤ C + 1 := le_add_of_nonneg_right (by norm_num)

/-- The bound is uniform before every actual moving trace plane as well
as before the shift and alignment. It descends through the original
isometric inclusion of the weighted source in its raw jet space. -/
theorem exists_uniform_neckScaled_source_bound_of_norm_le
    (δ : ℝ) (hδ : 0 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ B > (0 : ℝ), ∀ (e : E ≃L[ℝ] E) (a : ℝ)
      (planes : Bool → ℝ → Submodule ℝ E),
      ‖e.toContinuousLinearMap‖ ≤ L →
        ‖Real.exp (δ * |a|) •
          (K.sourceFunctional hδ a e : StripW1p δ planes 4 →L[ℝ] ℝ)‖ ≤ B := by
  obtain ⟨B, hB, hBound⟩ :=
    K.exists_uniform_neckScaled_ambient_bound_of_norm_le δ hδ L hL
  refine ⟨B, hB, ?_⟩
  intro e a planes he
  apply ContinuousLinearMap.opNorm_le_bound _ hB.le
  intro x
  change ‖(Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e) x.val‖ ≤ B * ‖x‖
  exact ((Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e).le_opNorm x.val).trans
    (mul_le_mul_of_nonneg_right (hBound e a he) (norm_nonneg _))

/-- All original fibre isometries share one rescaled source bound. The
alignment may vary arbitrarily with the neck; no new phase is selected. -/
theorem exists_uniform_neckScaled_source_bound_isometries
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ B > (0 : ℝ), ∀ (e : E ≃ₗᵢ[ℝ] E) (a : ℝ)
      (planes : Bool → ℝ → Submodule ℝ E),
      ‖Real.exp (δ * |a|) •
        (K.sourceFunctional hδ a e.toContinuousLinearEquiv :
          StripW1p δ planes 4 →L[ℝ] ℝ)‖ ≤ B := by
  obtain ⟨B, hB, hBound⟩ :=
    K.exists_uniform_neckScaled_source_bound_of_norm_le δ hδ 1 zero_le_one
  refine ⟨B, hB, fun e a planes ↦ hBound e.toContinuousLinearEquiv a planes ?_⟩
  exact e.toLinearIsometry.norm_toContinuousLinearMap_le

/-- In the original unscaled norm the same functional decays at the
retained exponential rate. The bound precedes all shifts, isometries and
trace planes, including both signs of a continuation breaking. -/
theorem exists_uniform_source_decay_bound_isometries
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ B > (0 : ℝ), ∀ (e : E ≃ₗᵢ[ℝ] E) (a : ℝ)
      (planes : Bool → ℝ → Submodule ℝ E),
      ‖(K.sourceFunctional hδ a e.toContinuousLinearEquiv :
          StripW1p δ planes 4 →L[ℝ] ℝ)‖ ≤ B * Real.exp (-δ * |a|) := by
  obtain ⟨B, hB, hBound⟩ := K.exists_uniform_neckScaled_source_bound_isometries δ hδ
  refine ⟨B, hB, ?_⟩
  intro e a planes
  let f : StripW1p δ planes 4 →L[ℝ] ℝ :=
    K.sourceFunctional hδ a e.toContinuousLinearEquiv
  have h := hBound e a planes
  change ‖Real.exp (δ * |a|) • f‖ ≤ B at h
  have hCancel : Real.exp (-δ * |a|) * Real.exp (δ * |a|) = 1 := by
    rw [← Real.exp_add, show -δ * |a| + δ * |a| = 0 by ring, Real.exp_zero]
  calc
    ‖f‖ = ‖Real.exp (-δ * |a|) • (Real.exp (δ * |a|) • f)‖ := by
      rw [smul_smul, hCancel, one_smul]
    _ ≤ ‖Real.exp (-δ * |a|)‖ * ‖Real.exp (δ * |a|) • f‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ = Real.exp (-δ * |a|) * ‖Real.exp (δ * |a|) • f‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-δ * |a|) * B :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = B * Real.exp (-δ * |a|) := mul_comm _ _

end InteriorPhaseTest

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
