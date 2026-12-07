module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlices

/-! Quantitative norm of the **same** physical phase covectors, on the
original fixed positive-weight strip sources. The rescaled probe is
uniform because the test moves out along the growing two-ended weight. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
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

/-- Rescaling by the neck weight, with the original compact cutoff
unchanged. This is the test density on the weighted raw value. -/
def neckScaledTestFunction (δ a : ℝ) (z : Point) : ℝ :=
  K.cutoff (z + (a, 0)) * Real.exp (δ * (|a| - |z.1|))

theorem neckScaledTest_memLp (δ a : ℝ) : MemLp (K.neckScaledTestFunction δ a) qDual ν := by
  have hc : Continuous (K.neckScaledTestFunction δ a) :=
    (K.smooth.continuous.comp (continuous_id.add continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_fst.abs)))
  have hs : HasCompactSupport (fun z : Point ↦ K.cutoff (z + (a, 0))) :=
    K.compact.comp_homeomorph (Homeomorph.addRight ((a, 0) : Point))
  exact hc.memLp_of_hasCompactSupport hs.mul_right

def neckScaledTest (δ a : ℝ) : Lp ℝ qDual ν :=
  (K.neckScaledTest_memLp δ a).toLp (K.neckScaledTestFunction δ a)

private theorem shiftedTest_ae_for_bound (a : ℝ) :
    K.shiftedTest a =ᵐ[ν] fun z ↦ K.cutoff (z + (a, 0)) :=
  (nativeStripTranslateLp_ae qDual a _).trans
    ((measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp
      K.cutoff_memLp.coeFn_toLp)

/-- All of the cutoff support shifts with the same neck. The triangle
inequality bounds the exponent on that support, uniformly in the shift
and without any use of an unknown smooth phase extension. -/
theorem norm_neckScaledTest_le (δ : ℝ) (hδ : 0 ≤ δ) (a R : ℝ)
    (hR : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R) :
    ‖K.neckScaledTest δ a‖ ≤
      Real.exp (δ * R) * ‖K.cutoff_memLp.toLp K.cutoff‖ := by
  have hShift : ‖K.shiftedTest a‖ = ‖K.cutoff_memLp.toLp K.cutoff‖ :=
    (nativeStripTranslateLp qDual a).norm_map _
  rw [← hShift]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(K.neckScaledTest_memLp δ a).coeFn_toLp, K.shiftedTest_ae_for_bound a]
    with z hz hCut
  have hz' : K.neckScaledTest δ a z = K.neckScaledTestFunction δ a z := hz
  rw [hz', hCut, neckScaledTestFunction]
  by_cases h : K.cutoff (z + (a, 0)) = 0
  · simp [h]
  · have hSupport : |z.1 + a| ≤ R := hR _ (subset_tsupport _ h)
    have hTri : |a| ≤ |z.1 + a| + |z.1| := by
      calc
        |a| = |(z.1 + a) - z.1| := by rw [add_sub_cancel_left]
        _ ≤ _ := abs_sub _ _
    have hExp : Real.exp (δ * (|a| - |z.1|)) ≤ Real.exp (δ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hSupport, hTri]) hδ)
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _), mul_comm ‖K.cutoff _‖]
    exact mul_le_mul_of_nonneg_right hExp (norm_nonneg _)

/-- The literal original weighted covector times the longitudinal
exponential is exactly pairing with the bounded rescaled test. -/
theorem neckScaled_ambient_eq_pairing (δ : ℝ) (hδ : 0 ≤ δ) (a : ℝ)
    (e : E ≃L[ℝ] E) :
    Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e =
      (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4)
        (K.neckScaledTest δ a)).comp
        (((K.covector.comp e.toContinuousLinearMap).comp
          (ContinuousLinearMap.fst ℝ E (E × E))).compLpL 4 ν) := by
  let L := (K.covector.comp e.toContinuousLinearMap).comp
    (ContinuousLinearMap.fst ℝ E (E × E))
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply, smul_eq_mul, K.ambientFunctional_apply,
    ← integral_const_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(K.neckScaledTest_memLp δ a).coeFn_toLp, L.coeFn_compLpL x] with z hz hl
  have hz' : K.neckScaledTest δ a z = K.neckScaledTestFunction δ a z := hz
  change Real.exp (δ * |a|) *
      (K.cutoff (z + (a, 0)) * (Real.exp (-δ * |z.1|) * K.covector (e ((x z).1)))) =
    K.neckScaledTest δ a z * ((L.compLpL 4 ν x) z)
  rw [hz', hl, neckScaledTestFunction]
  change _ = (K.cutoff (z + (a, 0)) * Real.exp (δ * (|a| - |z.1|))) *
    K.covector (e ((x z).1))
  rw [show δ * (|a| - |z.1|) = δ * |a| + -δ * |z.1| by ring, Real.exp_add]
  ring

/-- Uniform in *all* shifts at the fixed weight. Equivalently the
unscaled dual norm is bounded by a fixed constant times exp(-δ |a|). -/
theorem exists_uniform_neckScaled_ambient_bound (δ : ℝ) (hδ : 0 ≤ δ)
    (e : E ≃L[ℝ] E) :
    ∃ B > (0 : ℝ), ∀ a : ℝ, ‖Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e‖ ≤ B := by
  obtain ⟨R, hR⟩ := K.compact.isCompact.isBounded.subset_closedBall (0 : Point)
  have hR₁ : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R := by
    intro w hw
    have hh := hR hw
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hh
    exact (le_max_left _ _).trans hh
  let pair : Lp ℝ qDual ν →L[ℝ] (Lp ℝ 4 ν →L[ℝ] ℝ) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4
  let read : Raw →L[ℝ] Lp ℝ 4 ν :=
    ((K.covector.comp e.toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ E (E × E))).compLpL 4 ν
  let C := (‖pair‖ * (Real.exp (δ * R) * ‖K.cutoff_memLp.toLp K.cutoff‖)) * ‖read‖
  refine ⟨C + 1, by dsimp [C]; positivity, fun a ↦ ?_⟩
  rw [K.neckScaled_ambient_eq_pairing]
  change ‖(pair (K.neckScaledTest δ a)).comp read‖ ≤ C + 1
  calc
    _ ≤ ‖pair (K.neckScaledTest δ a)‖ * ‖read‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C := mul_le_mul_of_nonneg_right
      ((pair.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (K.norm_neckScaledTest_le δ hδ a R hR₁) (norm_nonneg _))) (norm_nonneg _)
    _ ≤ _ := le_add_of_nonneg_right (by norm_num)

/-- The bound descends to every literal moving trace domain without
projecting the source or altering its weight. -/
theorem exists_uniform_neckScaled_source_bound (δ : ℝ) (hδ : 0 ≤ δ)
    (e : E ≃L[ℝ] E) : ∃ B > (0 : ℝ), ∀ (a : ℝ)
      (planes : Bool → ℝ → Submodule ℝ E),
      ‖Real.exp (δ * |a|) •
        (K.sourceFunctional hδ a e : StripW1p δ planes 4 →L[ℝ] ℝ)‖ ≤ B := by
  obtain ⟨B,hB,hBounds⟩ := K.exists_uniform_neckScaled_ambient_bound δ hδ e
  refine ⟨B,hB, fun a planes ↦ ContinuousLinearMap.opNorm_le_bound _ hB.le (fun x ↦ ?_)⟩
  change ‖(Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e) x.val‖ ≤ B * ‖x‖
  exact ((Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e).le_opNorm x.val).trans
    (mul_le_mul_of_nonneg_right (hBounds a) (norm_nonneg _))

end InteriorPhaseTest

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
