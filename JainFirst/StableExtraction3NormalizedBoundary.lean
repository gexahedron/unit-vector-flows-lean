module

public import JainFirst.StableExtraction3Cayley

/-!
# Normalization points in the finite-distance boundary branch

The radial direction is defined also at zero. In the rescaled Cayley coordinates,
a point of radius `t` lies at imaginary height `(1 - t) / ((1 + t) ε)`.
At that point the source derivative has norm `ε (1 + t)² / 2`.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.StableExtraction

/-- The radial unit direction, with value one at the origin. -/
@[expose] def boundaryDirection (c : ℂ) : ℂ := if c = 0 then 1 else ‖c‖⁻¹ • c

/-- The radial direction has unit norm even at the origin. -/
theorem norm_boundaryDirection (c : ℂ) : ‖boundaryDirection c‖ = 1 := by
  by_cases hc : c = 0
  · simp [boundaryDirection, hc]
  · simp [boundaryDirection, hc, norm_inv, norm_ne_zero_iff.2 hc]

/-- Multiplying the radial direction by the radius recovers the original centre. -/
theorem norm_smul_boundaryDirection (c : ℂ) : ‖c‖ • boundaryDirection c = c := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [boundaryDirection, hc, norm_ne_zero_iff.2 hc]

/-- The half-plane coordinate of a radial disc point at scale `ε`. -/
@[expose] def halfPlaneNormalizationPoint (t ε : ℝ) : ℂ :=
  I * ((1 - t) / (1 + t) / ε : ℝ)

/-- The normalization point remains in the closed half-plane for radii at most one. -/
theorem halfPlaneNormalizationPoint_mem {t ε : ℝ}
    (ht : t ∈ Icc 0 1) (hε : 0 < ε) :
    halfPlaneNormalizationPoint t ε ∈ boundaryHalfPlane := by
  change 0 ≤ (halfPlaneNormalizationPoint t ε).im
  simp only [halfPlaneNormalizationPoint, mul_im, I_re, I_im, ofReal_im, ofReal_re,
    zero_mul, one_mul, zero_add]
  exact div_nonneg (div_nonneg (sub_nonneg.2 ht.2) (by linarith [ht.1])) hε.le

private theorem denominator_at_normalization {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (ε : ℂ) * halfPlaneNormalizationPoint t ε + I = ((2 / (1 + t) : ℝ) : ℂ) * I := by
  have he : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  have ht' : ((1 : ℂ) + t) ≠ 0 := by exact_mod_cast (show (1 : ℝ) + t ≠ 0 by linarith)
  simp only [halfPlaneNormalizationPoint, ofReal_div, ofReal_sub, ofReal_add, ofReal_one,
    ofReal_ofNat]
  field_simp
  ring

/-- The normalized Cayley source map sends its distinguished point to the radial centre. -/
theorem halfPlaneRescale_normalizationPoint {ζ : ℂ} {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 < ε) :
    halfPlaneRescale ζ ε (halfPlaneNormalizationPoint t ε) = t • ζ := by
  have he : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  have ht' : ((1 : ℂ) + t) ≠ 0 := by exact_mod_cast (show (1 : ℝ) + t ≠ 0 by linarith)
  have hden := denominator_at_normalization ht hε
  rw [halfPlaneRescale, hden]
  simp only [halfPlaneNormalizationPoint, ofReal_div, ofReal_sub, ofReal_add, ofReal_one,
    ofReal_ofNat, real_smul]
  field_simp
  ring

/-- At the normalization point the complex source derivative has a precise nonzero scale. -/
theorem norm_deriv_halfPlaneRescale_normalizationPoint
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t ε : ℝ} (ht : t ∈ Icc 0 1) (hε : 0 < ε) :
    ‖deriv (halfPlaneRescale ζ ε) (halfPlaneNormalizationPoint t ε)‖ =
      ε * (1 + t) ^ 2 / 2 := by
  have htpos : 0 < 1 + t := by linarith [ht.1]
  rw [(hasDerivAt_halfPlaneRescale hε.le
    (halfPlaneNormalizationPoint_mem ht hε)).deriv,
    denominator_at_normalization ht.1 hε]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_ofNat, norm_I, hζ,
    mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hε,
    abs_of_pos htpos]
  field_simp
  ring

/-- A finite normalized boundary distance yields a convergent normalization point.
The limiting imaginary height is half that distance. -/
theorem tendsto_halfPlaneNormalizationPoint_of_finite_distance
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {b : ℝ} (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0))
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop (𝓝 b)) :
    Tendsto (fun n ↦ halfPlaneNormalizationPoint ‖c n‖ (ε n)) atTop
      (𝓝 (I * (b / 2 : ℝ))) := by
  have hnorm : Tendsto (fun n ↦ ‖c n‖) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
      (hgap.mul hε₀)
    have heq (n : ℕ) : 1 - ((1 - ‖c n‖) / ε n) * ε n = ‖c n‖ := by
      rw [div_mul_cancel₀ _ (hε n).ne']; ring
    simpa only [mul_zero, sub_zero, heq] using h
  have h : Tendsto (fun n ↦ ((1 - ‖c n‖) / ε n) / (1 + ‖c n‖)) atTop (𝓝 (b / 2)) := by
    convert hgap.div (tendsto_const_nhds.add hnorm) (by norm_num : (1 : ℝ) + 1 ≠ 0) using 1
    norm_num
  have heq (n : ℕ) : (1 - ‖c n‖) / (1 + ‖c n‖) / ε n =
      ((1 - ‖c n‖) / ε n) / (1 + ‖c n‖) := by ring
  simpa only [halfPlaneNormalizationPoint, heq, Function.comp_def] using
    tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp h)

end JainFirst.StableExtraction
