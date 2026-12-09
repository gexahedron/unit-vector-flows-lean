module

public import JainFirst.Floer.Polygon
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The output puncture is stationary at the angle-zero cut

A `PolygonDomain` lists its punctures by angles `0 ≤ angle 0 < angle 1 < … < 2π`.
At a domain whose output angle is exactly `0`, every family of domains whose puncture
positions are differentiable at the base point has a stationary output puncture to first
order: its real part attains the global maximum `1`, and the ordering of the punctures forces
its imaginary part to be nonnegative nearby.

This is the coordinate fact behind the obstruction to V4 operator charts at cut
representatives (`CutObstruction.lean`).
-/

public noncomputable section

open Complex Filter Function Metric Set Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon

open Floer

private theorem norm_exp_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * I) - 1‖ = ‖2 * Real.sin (θ / 2)‖ := by
  rw [mul_comm]
  exact Complex.norm_exp_I_mul_ofReal_sub_one θ

/-- A puncture whose angle lies strictly inside `(0, 2π)` is not the point `1`. -/
private theorem norm_puncture_sub_one_pos {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    (hi : 0 < d.angle i) : 0 < ‖d.puncture i - 1‖ := by
  rw [PolygonDomain.puncture, norm_exp_mul_I_sub_one]
  have h₁ : 0 < d.angle i / 2 := by positivity
  have h₂ : d.angle i / 2 < Real.pi := by linarith [d.angle_lt i]
  have := Real.sin_pos_of_pos_of_lt_pi h₁ h₂
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  positivity

/-- If the output puncture lies in the open lower half plane, the next puncture is closer to
`1` than a fixed multiple of the distance of the output puncture to `1`. -/
private theorem norm_puncture_one_sub_one_lt {n : ℕ} (d : PolygonDomain (n + 1))
    (him : (d.puncture 0).im < 0) :
    ‖d.puncture 1 - 1‖ < Real.pi / 2 * ‖d.puncture 0 - 1‖ := by
  have hθ0 := d.angle_nonneg 0
  have hθ1 := d.angle_lt 1
  have h01 : d.angle 0 < d.angle 1 := d.ordered (by simp)
  -- The output angle lies in `(π, 2π)`.
  have hsin : Real.sin (d.angle 0) < 0 := by
    have : (d.puncture 0).im = Real.sin (d.angle 0) := by
      rw [PolygonDomain.puncture, Complex.exp_ofReal_mul_I_im]
    linarith
  have hπ : Real.pi < d.angle 0 := by
    by_contra h
    exact (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (not_lt.1 h))) hsin
  -- Distance of the next puncture to `1`.
  have hP1 : ‖d.puncture 1 - 1‖ ≤ 2 * Real.pi - d.angle 1 := by
    have he : d.puncture 1 = Complex.exp (I * ((d.angle 1 - 2 * Real.pi : ℝ) : ℂ)) := by
      rw [PolygonDomain.puncture, mul_comm]
      have : I * ((d.angle 1 - 2 * Real.pi : ℝ) : ℂ) =
          I * (d.angle 1 : ℂ) - 2 * Real.pi * I := by push_cast; ring
      rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [he]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  -- Distance of the output puncture to `1`, by Jordan's inequality.
  have hP0 : 2 / Real.pi * (2 * Real.pi - d.angle 0) ≤ ‖d.puncture 0 - 1‖ := by
    rw [PolygonDomain.puncture, norm_exp_mul_I_sub_one]
    have hx0 : 0 ≤ Real.pi - d.angle 0 / 2 := by linarith
    have hx1 : Real.pi - d.angle 0 / 2 ≤ Real.pi / 2 := by linarith
    have hj := Real.mul_le_sin hx0 hx1
    rw [Real.sin_pi_sub] at hj
    have hs : 0 ≤ Real.sin (d.angle 0 / 2) := le_trans (by positivity) hj
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : 2 / Real.pi * (2 * Real.pi - d.angle 0) = 2 * (2 / Real.pi * (Real.pi - d.angle 0 / 2)) := by
      ring
    rw [this]
    linarith
  have hpi := Real.pi_pos
  have : 2 * Real.pi - d.angle 1 < Real.pi / 2 * ‖d.puncture 0 - 1‖ := by
    have h := mul_le_mul_of_nonneg_left hP0 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    have : Real.pi / 2 * (2 / Real.pi * (2 * Real.pi - d.angle 0)) = 2 * Real.pi - d.angle 0 := by
      field_simp
    linarith
  linarith

/-- **Output stationarity at the cut.** If the output angle of the base domain is `0` and the
puncture positions vary differentiably, the output puncture has zero derivative. -/
theorem hasFDerivAt_outputPuncture_of_cut {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {n : ℕ} (dom : B → PolygonDomain (n + 1)) (hcut : (dom 0).angle 0 = 0)
    (hdiff : DifferentiableAt ℝ (fun b i ↦ (dom b).puncture i) 0) :
    HasFDerivAt (fun b ↦ (dom b).puncture 0) (0 : B →L[ℝ] ℂ) 0 := by
  have hd0 : DifferentiableAt ℝ (fun b ↦ (dom b).puncture 0) 0 :=
    differentiableAt_pi.1 hdiff 0
  have hd1 : ContinuousAt (fun b ↦ (dom b).puncture 1) 0 :=
    (differentiableAt_pi.1 hdiff 1).continuousAt
  set D0 := fderiv ℝ (fun b ↦ (dom b).puncture 0) 0
  have hD0 : HasFDerivAt (fun b ↦ (dom b).puncture 0) D0 0 := hd0.hasFDerivAt
  have hbase : (dom 0).puncture 0 = 1 := by simp [PolygonDomain.puncture, hcut]
  -- Real part: global maximum.
  have hre : reCLM.comp D0 = 0 := by
    refine IsLocalMax.hasFDerivAt_eq_zero ?_ (reCLM.hasFDerivAt.comp 0 hD0)
    refine Eventually.of_forall fun b ↦ ?_
    simp only [comp_apply, reCLM_apply, hbase, one_re]
    rw [PolygonDomain.puncture, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_le_one _
  -- Imaginary part: local minimum, from the ordering of the punctures.
  have him : imCLM.comp D0 = 0 := by
    refine IsLocalMin.hasFDerivAt_eq_zero ?_ (imCLM.hasFDerivAt.comp 0 hD0)
    have hpos := norm_puncture_sub_one_pos (dom 0) 1
      (by rw [← hcut]; exact (dom 0).ordered (by simp))
    set r := ‖(dom 0).puncture 1 - 1‖ / 2 with hr
    have hr0 : 0 < r := by positivity
    have h1 : ∀ᶠ b in 𝓝 (0 : B), ‖(dom b).puncture 1 - (dom 0).puncture 1‖ < r := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.1 hd1) r hr0
    have h0 : ∀ᶠ b in 𝓝 (0 : B), ‖(dom b).puncture 0 - 1‖ < 2 / Real.pi * r := by
      have := (Metric.tendsto_nhds.1 hd0.continuousAt) (2 / Real.pi * r)
        (by have := Real.pi_pos; positivity)
      simpa only [dist_eq_norm, hbase] using this
    filter_upwards [h0, h1] with b hb0 hb1
    simp only [comp_apply, imCLM_apply, hbase, one_im]
    by_contra hneg
    replace hneg := not_le.1 hneg
    have hlt := norm_puncture_one_sub_one_lt (dom b) hneg
    have hge : r < ‖(dom b).puncture 1 - 1‖ := by
      have := norm_sub_norm_le ((dom 0).puncture 1 - 1) ((dom 0).puncture 1 - (dom b).puncture 1)
      rw [norm_sub_rev ((dom 0).puncture 1) ((dom b).puncture 1)] at this
      have heq : (dom 0).puncture 1 - 1 - ((dom 0).puncture 1 - (dom b).puncture 1) =
          (dom b).puncture 1 - 1 := by ring
      rw [heq] at this
      linarith
    have hpi := Real.pi_pos
    have : Real.pi / 2 * ‖(dom b).puncture 0 - 1‖ < r := by
      have := mul_lt_mul_of_pos_left hb0 (by positivity : (0 : ℝ) < Real.pi / 2)
      have h' : Real.pi / 2 * (2 / Real.pi * r) = r := by field_simp
      linarith
    linarith
  have hD : D0 = 0 := by
    ext b
    apply Complex.ext
    · simpa using congrArg (fun T : B →L[ℝ] ℝ ↦ T b) hre
    · simpa using congrArg (fun T : B →L[ℝ] ℝ ↦ T b) him
  rw [← hD]
  exact hD0

end JainFirst.Unconditional.Polygon
