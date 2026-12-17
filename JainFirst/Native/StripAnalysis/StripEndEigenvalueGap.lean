module

public import JainFirst.NativeInterface.V2.Sobolev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The actual framed end inequality bounds every nonzero smooth eigenmode. -/

public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The norm in the specified spectral inequality cancels on an actual eigenfunction.
No isometry to a scalar mode model is needed. -/
theorem le_abs_eigenvalue_of_spectralGapRealization
    {A : (ℝ → V) → ℝ → V} {L U : Submodule ℝ V} {gap μ : ℝ}
    (hGap : SpectralGapRealization A L U gap) (v : ℝ → V)
    (hv : ContDiffOn ℝ 1 v (Icc (0 : ℝ) 1))
    (hL : v 0 ∈ L) (hU : v 1 ∈ U)
    (hNonzero : ∃ t ∈ Icc (0 : ℝ) 1, v t ≠ 0)
    (hEig : ∀ t ∈ Icc (0 : ℝ) 1, A v t = μ • v t) :
    gap ≤ |μ| := by
  let f (t : ℝ) : ℝ := ‖v t‖ ^ 2
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) := hv.continuousOn.norm.pow 2
  have hPos : 0 < ∫ t in Icc (0 : ℝ) 1, f t := by
    obtain ⟨t, ht, hn⟩ := hNonzero
    have hLt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (show (0 : ℝ) < 1 by norm_num) (continuous_const.continuousOn :
        ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc (0 : ℝ) 1))
      hc (fun s _ ↦ sq_nonneg ‖v s‖) ⟨t, ht, sq_pos_of_pos (norm_pos_iff.mpr hn)⟩
    rwa [intervalIntegral.integral_const, smul_zero, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at hLt
  have hInt : (∫ t in Icc (0 : ℝ) 1, ‖A v t‖ ^ 2) =
      |μ| ^ 2 * (∫ t in Icc (0 : ℝ) 1, f t) := by
    calc
      _ = ∫ t in Icc (0 : ℝ) 1, |μ| ^ 2 * f t := by
        refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        rw [hEig t ht, norm_smul, Real.norm_eq_abs, mul_pow]
      _ = _ := integral_const_mul _ _
  have hBound := hGap.2 v hv hL hU
  rw [hInt] at hBound
  have hSq : gap ^ 2 ≤ |μ| ^ 2 := le_of_mul_le_mul_right hBound hPos
  by_contra! hh
  nlinarith only [hSq, mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg hGap.1 (abs_nonneg μ))]

end JainFirst.Native.StripAnalysis

