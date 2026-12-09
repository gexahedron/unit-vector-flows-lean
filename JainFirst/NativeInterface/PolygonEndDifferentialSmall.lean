module

public import JainFirst.NativeInterface.PolygonEndMeasure
import Mathlib.Analysis.Complex.Schwarz
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! The conformal scale of the actual output chart tends to zero on every
fixed interior time band considered below. This follows from the native
uniform puncture limit and the complex derivative estimate on a fixed ball. -/

public noncomputable section

open Filter Metric Set
open scoped Topology

namespace JainFirst.Floer.StripLikeEnd

variable {n : ℕ} {d : PolygonDomain n}

theorem mem_output_coordinateInterior_iff (z : ℂ) :
    z ∈ coordinateInterior (0 : Fin (n + 1)) ↔ z.re < 0 ∧ z.im ∈ Ioo 0 1 := by
  rw [mem_coordinateInterior_iff]
  change (z.re, z.im) ∈ interior (Iic (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ↔ _
  rw [interior_prod_eq, interior_Iic, interior_Icc]
  rfl

/-- The actual disc-coordinate conformal scale vanishes on the negative end,
uniformly on an interior time band of fixed, positive width. -/
theorem eventually_norm_deriv_output_le (a : StripLikeEnd d 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4),
      ‖deriv a.complexFun ((s : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
  have hclose := Metric.tendstoUniformlyOn_iff.1 a.tendsTo_puncture
    (ε / 16) (by positivity)
  change ∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
    dist (d.puncture 0) (a.toFun (s, t)) < ε / 16 at hclose
  obtain ⟨R, hR⟩ := eventually_atBot.1 hclose
  filter_upwards [eventually_le_atBot (min R 0 - 1)] with s hs t ht
  let w : ℂ := (s : ℂ) + (t : ℂ) * Complex.I
  have hwre : w.re = s := by simp [w, Complex.mul_re]
  have hwim : w.im = t := by simp [w, Complex.mul_im]
  have hcoords (v : ℂ) (hv : v ∈ ball w (1 / 8)) :
      v.re ≤ R ∧ v.re < 0 ∧ v.im ∈ Ioo 0 1 := by
    have hd : ‖v - w‖ < 1 / 8 := by simpa only [mem_ball, dist_eq_norm] using hv
    have hre : |v.re - s| < 1 / 8 := by
      simpa only [Complex.sub_re, hwre] using (Complex.abs_re_le_norm (v - w)).trans_lt hd
    have him : |v.im - t| < 1 / 8 := by
      simpa only [Complex.sub_im, hwim] using (Complex.abs_im_le_norm (v - w)).trans_lt hd
    obtain ⟨hr₁, hr₂⟩ := abs_lt.1 hre
    obtain ⟨ht₁, ht₂⟩ := abs_lt.1 him
    have hminR := min_le_left R (0 : ℝ)
    have hmin0 := min_le_right R (0 : ℝ)
    exact ⟨by linarith, by linarith, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hsub : ball w (1 / 8) ⊆ coordinateInterior (0 : Fin (n + 1)) := by
    intro v hv
    exact (mem_output_coordinateInterior_iff v).2 (hcoords v hv).2
  have hf (v : ℂ) (hv : v ∈ ball w (1 / 8)) :
      dist (a.complexFun v) (d.puncture 0) < ε / 16 := by
    rw [dist_comm]
    exact hR v.re (hcoords v hv).1 v.im ⟨(hcoords v hv).2.2.1.le, (hcoords v hv).2.2.2.le⟩
  have hw : w ∈ ball w (1 / 8) := mem_ball_self (by norm_num)
  have hmap : MapsTo a.complexFun (ball w (1 / 8)) (closedBall (a.complexFun w) (ε / 8)) := by
    intro v hv
    apply mem_closedBall.2
    have hs := dist_triangle (a.complexFun v) (d.puncture 0) (a.complexFun w)
    rw [dist_comm (d.puncture 0)] at hs
    linarith [hf v hv, hf w hw]
  have hbound := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (a.differentiableOn_complexFun.mono hsub) hmap (by norm_num : (0 : ℝ) < 1 / 8)
  have h₁ := (fderiv ℂ a.complexFun w).le_opNorm (1 : ℂ)
  rw [norm_one, mul_one] at h₁
  change ‖(fderiv ℂ a.complexFun w) 1‖ ≤ ε
  exact h₁.trans (hbound.trans_eq (by ring))

end JainFirst.Floer.StripLikeEnd
