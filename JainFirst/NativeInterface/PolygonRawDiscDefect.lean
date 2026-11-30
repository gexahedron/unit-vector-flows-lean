module

public import JainFirst.NativeInterface.PolygonEndJet
import Mathlib.Tactic.Module
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! A scalar direction in the complex line already detects loss of the
vanishing coordinate scale in an unscaled polygon residual. -/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface

private theorem abs_apply_le_norm_mul_CR (D : ℂ →L[ℝ] ℝ) (a : ℂ) :
    |D a| ≤ 2 * ‖a‖ * ‖(D Complex.I : ℂ) - Complex.I * (D 1 : ℂ)‖ := by
  let r := (D Complex.I : ℂ) - Complex.I * (D 1 : ℂ)
  have hr : r.re = D Complex.I := by simp [r, Complex.mul_re]
  have hi : r.im = -D 1 := by simp [r, Complex.mul_im]
  have h₁ : |D 1| ≤ ‖r‖ := by simpa only [hi, abs_neg] using Complex.abs_im_le_norm r
  have h₂ : |D Complex.I| ≤ ‖r‖ := by simpa only [hr] using Complex.abs_re_le_norm r
  have ha : a.re • (1 : ℂ) + a.im • Complex.I = a := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have heq : D a = a.re * D 1 + a.im * D Complex.I := by
    calc
      D a = D (a.re • (1 : ℂ) + a.im • Complex.I) := congrArg D ha.symm
      _ = _ := (D.map_add _ _).trans
        (congrArg₂ (· + ·) (D.map_smul a.re 1) (D.map_smul a.im Complex.I))
  change |D a| ≤ 2 * ‖a‖ * ‖r‖
  calc
    |D a| = |a.re * D 1 + a.im * D Complex.I| := by rw [heq]
    _ ≤ |a.re| * |D 1| + |a.im| * |D Complex.I| := by
      simpa only [abs_mul] using abs_add_le (a.re * D 1) (a.im * D Complex.I)
    _ ≤ ‖a‖ * ‖r‖ + ‖a‖ * ‖r‖ := add_le_add
      (mul_le_mul (Complex.abs_re_le_norm a) h₁ (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (Complex.abs_im_le_norm a) h₂ (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The unscaled disc expression restricted to one real line in the flat complex target. -/
def polygonRawDiscDefect (S : SobolevData) (ξ : ℂ → ℝ) (w : ℂ) : ℂ :=
  S.weight w • ((fderiv ℝ ξ w Complex.I : ℂ) - Complex.I * (fderiv ℝ ξ w 1 : ℂ))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}

/-- The actual transverse raw jet slot is bounded by the unscaled residual
times the vanishing conformal scale of the original end chart. -/
theorem abs_weightedJet_transverse_le_rawDiscDefect (D : Perturbation (form := form) d)
    {S : SobolevData} {δ : ℝ} (hC : CylindricalOnEnds D S δ)
    (i : Fin (n + 1)) (ξ : ℂ → ℝ) {z : ℂ}
    (hz : z ∈ Floer.StripLikeEnd.coordinateInterior i) :
    |(weightedJet S d ξ ((D.endChart i).complexFun z)).2.2| ≤
      2 * ‖deriv (D.endChart i).complexFun z‖ *
        ‖polygonRawDiscDefect S ξ ((D.endChart i).complexFun z)‖ := by
  let a := D.endChart i
  let w := a.complexFun z
  have hp := (Floer.StripLikeEnd.mem_coordinateInterior_iff z).1 hz
  have hop := a.mapsTo_complexFun_interior hz
  have hmem : d.surface ∈ 𝓝 w :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds hop) (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hs : S.second w = Complex.I * deriv a.complexFun z :=
    (hC i (z.re, z.im) hp).2.1.trans
      ((a.conformal _ hp).trans (congrArg (Complex.I * ·) (a.fderiv_longitudinal_eq_deriv hz)))
  change |(weightedJet S d ξ w).2.2| ≤
    2 * ‖deriv a.complexFun z‖ * ‖polygonRawDiscDefect S ξ w‖
  have hb := abs_apply_le_norm_mul_CR (fderiv ℝ ξ w) (Complex.I * deriv a.complexFun z)
  rw [norm_mul, Complex.norm_I, one_mul] at hb
  rw [weightedJet, polygonRawDiscDefect, norm_smul]
  change |S.weight w * (fderivWithin ℝ ξ d.surface w (S.second w))| ≤ _
  rw [hs, fderivWithin_of_mem_nhds hmem, abs_mul, Real.norm_eq_abs]
  calc
    _ ≤ |S.weight w| * (2 * ‖deriv a.complexFun z‖ *
      ‖(fderiv ℝ ξ w Complex.I : ℂ) - Complex.I * (fderiv ℝ ξ w 1 : ℂ)‖) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by ring

end JainFirst.NativeInterface
