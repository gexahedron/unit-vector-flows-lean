module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndLocalization
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth positive exponentially localized physical windows

The time-end localization uses ordinary translates of one exact smooth
cutoff. All powers needed for continuous convolution are integrable
and their integrals are strictly positive.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- Smooth positive weight centred at the actual longitudinal position. -/
def cobordismFixedBoundary_timeEndWeight (d c s : ℝ) : ℝ :=
  Real.exp (-d * Real.sqrt (1 + (s - c) ^ 2))

theorem contDiff_cobordismFixedBoundary_timeEndWeight (d c : ℝ) :
    ContDiff ℝ ∞ (cobordismFixedBoundary_timeEndWeight d c) := by
  have H : ContDiff ℝ ∞ (fun s : ℝ ↦ 1 + (s - c) ^ 2) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)
  exact (contDiff_const.mul (H.sqrt (fun _ ↦ by positivity))).exp

theorem cobordismFixedBoundary_timeEndWeight_pos (d c s : ℝ) :
    0 < cobordismFixedBoundary_timeEndWeight d c s := Real.exp_pos _

theorem cobordismFixedBoundary_timeEndWeight_deriv (d c s : ℝ) :
    deriv (cobordismFixedBoundary_timeEndWeight d c) s =
      (-d * ((s - c) / Real.sqrt (1 + (s - c) ^ 2))) *
        cobordismFixedBoundary_timeEndWeight d c s := by
  have hs : HasDerivAt (fun x : ℝ ↦ x - c) 1 s := (hasDerivAt_id s).sub_const c
  have hu : HasDerivAt (fun x : ℝ ↦ 1 + (x - c) ^ 2) (2 * (s - c)) s := by
    simpa [pow_one] using (hs.pow 2).const_add 1
  have hr : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + (x - c) ^ 2))
      ((s - c) / Real.sqrt (1 + (s - c) ^ 2)) s := by
    convert hu.sqrt (by positivity) using 1
    field_simp
  change deriv (fun x : ℝ ↦ Real.exp (-d * Real.sqrt (1 + (x - c) ^ 2))) s = _
  simpa only [cobordismFixedBoundary_timeEndWeight, mul_comm (Real.exp _)] using ((hr.const_mul (-d)).exp).deriv

/-- The window changes no faster, relative to its own value, than the
prescribed small constant. -/
theorem norm_cobordismFixedBoundary_timeEndWeight_deriv_le {d : ℝ} (hd : 0 ≤ d) (c s : ℝ) :
    ‖deriv (cobordismFixedBoundary_timeEndWeight d c) s‖ ≤
      d * ‖cobordismFixedBoundary_timeEndWeight d c s‖ := by
  have h0 : 0 < Real.sqrt (1 + (s - c) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : |s - c| ≤ Real.sqrt (1 + (s - c) ^ 2) := by
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; linarith)
  have h2 : |(s - c) / Real.sqrt (1 + (s - c) ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos h0, div_le_one h0]
    exact h1
  rw [cobordismFixedBoundary_timeEndWeight_deriv, norm_mul, norm_mul, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_right (by
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right hd h2) (norm_nonneg _)

/-- Both the square and fourth power of the centred physical window are
integrable (as is every other positive integer power). -/
theorem integrable_cobordismFixedBoundary_timeEndWeight_pow {d : ℝ} (hd : 0 < d)
    {k : ℕ} (hk : 0 < k) :
    Integrable (fun s ↦ cobordismFixedBoundary_timeEndWeight d 0 s ^ k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : Integrable (fun s : ℝ ↦ Real.exp (-(d * k) * |s|)) :=
    by simpa only [neg_mul] using integrable_exp_neg_mul_abs (mul_pos hd hk')
  apply hx.mono' (((contDiff_cobordismFixedBoundary_timeEndWeight d 0).continuous.pow k).aestronglyMeasurable)
  exact Eventually.of_forall fun s ↦ by
    have H : |s| ≤ Real.sqrt (1 + s ^ 2) :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; linarith)
    change ‖Real.exp (-d * Real.sqrt (1 + (s - 0) ^ 2)) ^ k‖ ≤ _
    rw [sub_zero, ← Real.exp_nat_mul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left H (mul_pos hd hk').le
    nlinarith only [h]

theorem cobordismFixedBoundary_timeEndWeight_le_one {d : ℝ} (hd : 0 ≤ d) (c s : ℝ) :
    cobordismFixedBoundary_timeEndWeight d c s ≤ 1 := by
  rw [cobordismFixedBoundary_timeEndWeight, ← Real.exp_zero, Real.exp_le_exp]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (Real.sqrt_nonneg _)

theorem integral_cobordismFixedBoundary_timeEndWeight_pow_pos {d : ℝ} (hd : 0 < d)
    {k : ℕ} (hk : 0 < k) : 0 < ∫ s, cobordismFixedBoundary_timeEndWeight d 0 s ^ k := by
  rw [integral_pos_iff_support_of_nonneg (f := fun s ↦ cobordismFixedBoundary_timeEndWeight d 0 s ^ k)
    (fun s ↦ pow_nonneg (cobordismFixedBoundary_timeEndWeight_pos d 0 s).le k)
    (integrable_cobordismFixedBoundary_timeEndWeight_pow hd hk)]
  have he : support (fun s ↦ cobordismFixedBoundary_timeEndWeight d 0 s ^ k) = univ := by
    ext s
    simp [(cobordismFixedBoundary_timeEndWeight_pos d 0 s).ne']
  rw [he]
  simp

end JainFirst.Pairwise
