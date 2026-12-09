module

public import JainFirst.NativeInterface.V2.Strips
import TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Exact longitudinal cutoffs for the two native strip ends

The cutoff derivative lives in a bounded longitudinal window. Its norm hence
satisfies any prescribed positive exponential tail rate, with the constant
depending on the cutoff location and rate.
-/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => (ℝ × ℝ)

/-- The scalar cutoff at the end where (a s) tends to minus infinity. -/
@[expose] def stripTailCutoff (a R : ℝ) (z : Point) : ℝ :=
  TauCeti.Floer.pregluingCutoff (2 * (a * z.1 + R) + 1)

theorem contDiff_stripTailCutoff (a R : ℝ) : ContDiff ℝ ∞ (stripTailCutoff a R) :=
  TauCeti.Floer.contDiff_pregluingCutoff.comp (by fun_prop)

theorem stripTailCutoff_eq_one (a R : ℝ) (z : Point) (hz : a * z.1 ≤ -R - 1) :
    stripTailCutoff a R z = 1 :=
  TauCeti.Floer.pregluingCutoff_of_le_neg_one (by linarith)

theorem stripTailCutoff_eq_zero (a R : ℝ) (z : Point) (hz : -R ≤ a * z.1) :
    stripTailCutoff a R z = 0 :=
  TauCeti.Floer.pregluingCutoff_of_one_le (by linarith)

private theorem fderiv_stripTailCutoff (a R : ℝ) (z : Point) :
    fderiv ℝ (stripTailCutoff a R) z =
      (deriv TauCeti.Floer.pregluingCutoff (2 * (a * z.1 + R) + 1) * (2 * a)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ := by
  let l : Point →L[ℝ] ℝ := (2 * a) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL : HasFDerivAt (fun w : Point ↦ 2 * (a * w.1 + R) + 1) l z := by
    have hEq : (fun w : Point ↦ 2 * (a * w.1 + R) + 1) = fun w ↦ l w + (2 * R + 1) := by
      funext w
      change 2 * (a * w.1 + R) + 1 = (2 * a) * w.1 + (2 * R + 1)
      ring
    rw [hEq]
    exact l.hasFDerivAt.add_const _
  have hd := ((TauCeti.Floer.contDiff_pregluingCutoff (n := 1)).differentiable one_ne_zero
    (2 * (a * z.1 + R) + 1)).hasDerivAt
  have hcomp := hd.comp_hasFDerivAt z hL
  have heq : (TauCeti.Floer.pregluingCutoff ∘ fun w : Point ↦ 2 * (a * w.1 + R) + 1) =
      stripTailCutoff a R := rfl
  rw [heq] at hcomp
  simpa only [l, smul_smul] using hcomp.fderiv

/-- The tail cutoff has a bounded derivative supported in a finite longitudinal
window, expressed as an exponential estimate in the literal strip coordinate. -/
theorem exists_expDecay_fderiv_stripTailCutoff (a R κ : ℝ) (ha : |a| = 1) (hκ : 0 < κ) :
    ∃ C ≥ (0 : ℝ), ∀ z : Point, ‖fderiv ℝ (stripTailCutoff a R) z‖ ≤ C * Real.exp (-κ * |z.1|) := by
  obtain ⟨M, hM⟩ := TauCeti.Floer.exists_abs_deriv_pregluingCutoff_le
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hb (z : Point) : ‖fderiv ℝ (stripTailCutoff a R) z‖ ≤ 2 * M := by
    rw [fderiv_stripTailCutoff, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, ha]
    have hfst := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_one]
    calc _ ≤ (M * 2) * 1 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hM _) (by norm_num))
            hfst (norm_nonneg _) (by positivity)
      _ = 2 * M := by ring
  refine ⟨2 * M * Real.exp (κ * (|R| + 1)), by positivity, fun z ↦ ?_⟩
  by_cases hz : |z.1| ≤ |R| + 1
  · calc ‖fderiv ℝ (stripTailCutoff a R) z‖ ≤ 2 * M := hb z
      _ ≤ (2 * M * Real.exp (κ * (|R| + 1))) * Real.exp (-κ * |z.1|) := by
        rw [mul_assoc, ← Real.exp_add]
        have he : 1 ≤ Real.exp (κ * (|R| + 1) + -κ * |z.1|) :=
          Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hz hκ.le])
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * M)
  · have ht : 1 < |2 * (a * z.1 + R) + 1| := by
      have h1 := abs_sub_abs_le_abs_sub (a * z.1) (-R)
      rw [abs_mul, ha, one_mul, abs_neg, sub_neg_eq_add] at h1
      have h2 := abs_sub_abs_le_abs_sub (2 * (a * z.1 + R)) (-1)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_neg, abs_one, sub_neg_eq_add] at h2
      linarith
    rw [fderiv_stripTailCutoff, TauCeti.Floer.deriv_pregluingCutoff_of_one_lt_abs ht,
      zero_mul, zero_smul, ContinuousLinearMap.opNorm_zero]
    positivity

end JainFirst.Native.Slice.Block
