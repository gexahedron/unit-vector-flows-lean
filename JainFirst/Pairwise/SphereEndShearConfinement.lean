module

public import JainFirst.Pairwise.SphereEndRotationHamiltonian
import all JainFirst.Pairwise.PlaneHandleSmoothing

/-! Uniform confinement of the moving sphere-end shear trajectories. -/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace JainFirst.Pairwise.EdgeShear

/-- A global bound for the periodic height displacement. -/
theorem abs_shift_le {a : ℝ} (ha : 1 < a) (x : ℝ) :
    |shift a x| ≤ 1 / (a - 1) := by
  have hden : 0 < a - Real.cos (2 * x) :=
    sub_pos.mpr ((Real.cos_le_one _).trans_lt ha)
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  rw [shift, abs_div, abs_neg, abs_of_pos hden]
  apply (div_le_div_iff₀ hden ha').mpr
  have hs := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (2 * x)) ha'.le
  nlinarith [Real.cos_le_one (2 * x)]

end JainFirst.Pairwise.EdgeShear

namespace JainFirst.Pairwise.GraphTrace

/-- The actual width of either rounded corner in the retained source coordinate. -/
def sphereEndRoundingWidth (R : ℝ) : ℝ := 2 * horizontalTraceRotation.im * R

theorem sphereEndRoundingWidth_pos {R : ℝ} (hR : 0 < R) : 0 < sphereEndRoundingWidth R := by
  exact mul_pos (mul_pos (by norm_num) horizontalTraceRotation_im_pos) hR

theorem sphereEndRoundingWidth_lt_half {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    sphereEndRoundingWidth R < 1 / 2 := scale_radius_small hR hsmall

private theorem longitude_zero_of_before_rounding {R d : ℝ} (hR : 0 < R)
    (hd : d ≤ -sphereEndRoundingWidth R) : sphereEndLongitude R d = 0 := by
  change d ≤ -(2 * horizontalTraceRotation.im * R) at hd
  unfold sphereEndLongitude arcLongitudeCoordinate
  rw [arcPositivePart_of_neg hR hd,
    arcPositivePart_of_neg hR (d := d - Real.pi) (by linarith [Real.pi_pos])]
  norm_num

private theorem longitude_pi_of_after_rounding {R d : ℝ} (hR : 0 < R)
    (hd : Real.pi + sphereEndRoundingWidth R ≤ d) : sphereEndLongitude R d = Real.pi := by
  change Real.pi + 2 * horizontalTraceRotation.im * R ≤ d at hd
  unfold sphereEndLongitude arcLongitudeCoordinate
  rw [arcPositivePart_of_pos hR (d := d) (by linarith [Real.pi_pos]),
    arcPositivePart_of_pos hR (d := d - Real.pi) (by linarith)]
  ring

/-- Only the central rounding band can move: the two vertical tails have
exactly zero angular displacement. -/
theorem abs_sphereEndHeight_le_of_moving {R d : ℝ} (hR : 0 < R)
    (hzero : sphereEndLongitude R d ≠ 0) (hpi : sphereEndLongitude R d ≠ Real.pi) :
    |sphereEndHeight R d| ≤ sphereEndRoundingWidth R := by
  have hlo : -sphereEndRoundingWidth R ≤ d := by
    by_contra! h
    exact hzero (longitude_zero_of_before_rounding hR h.le)
  have hhi : d ≤ Real.pi + sphereEndRoundingWidth R := by
    by_contra! h
    exact hpi (longitude_pi_of_after_rounding hR h.le)
  have hl := sphereEndHeight_add_longitude R (-sphereEndRoundingWidth R)
  rw [longitude_zero_of_before_rounding hR le_rfl, add_zero] at hl
  have hu := sphereEndHeight_add_longitude R (Real.pi + sphereEndRoundingWidth R)
  rw [longitude_pi_of_after_rounding hR le_rfl] at hu
  apply abs_le.mpr
  constructor
  · have h := (sphereEndHeight_monotone hR) hlo
    rw [hl] at h
    exact h
  · have h := (sphereEndHeight_monotone hR) hhi
    linarith

/-- A common scale works on a neighborhood of the entire time interval
`[0,1]`: every moving trajectory stays where both height cutoffs equal one. -/
theorem abs_sphereEndShearTrajectory_lt_one {R a ε d t : ℝ}
    (hR : 0 < R) (hsmall : 4 * R < 1 / 2) (ha : 1 < a)
    (hε : 0 < ε) (hscale : ε < (a - 1) / 4) (ht : t ∈ Icc (-1 : ℝ) 2)
    (hzero : sphereEndLongitude R d ≠ 0) (hpi : sphereEndLongitude R d ≠ Real.pi) :
    |sphereEndHeight R d + t * ε * EdgeShear.shift a (sphereEndLongitude R d)| < 1 := by
  have hH := abs_sphereEndHeight_le_of_moving hR hzero hpi
  have hw := sphereEndRoundingWidth_lt_half hR hsmall
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  have ht' : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hεdiv : ε / (a - 1) < 1 / 4 := (div_lt_iff₀ ha').mpr (by nlinarith)
  have hperturb : |t * ε * EdgeShear.shift a (sphereEndLongitude R d)| ≤
      2 * (ε / (a - 1)) := by
    rw [abs_mul, abs_mul, abs_of_pos hε]
    calc
      |t| * ε * |EdgeShear.shift a (sphereEndLongitude R d)| ≤
          2 * ε * (1 / (a - 1)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right ht' hε.le)
          (EdgeShear.abs_shift_le ha _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- The positive-height shear can be chosen with the additional uniform
trajectory-confinement bound, without adding a hypothesis to its existence. -/
theorem exists_controlled_sphereEndShearData {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    ∃ D : SphereEndShearData R, D.scale < (D.angularParameter - 1) / 4 := by
  obtain ⟨a, ha, ε₀, hε₀, hshear⟩ := exists_sphereEndHeightShear hR hsmall
  let ε := min (ε₀ / 2) ((a - 1) / 8)
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  have hεsmall : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨hpos, _, hlower, hupper⟩ := hshear ε hε hεsmall
  refine ⟨⟨a, ε, ha, hε, hpos, hlower, hupper⟩, ?_⟩
  change ε < (a - 1) / 4
  have hbound : ε ≤ (a - 1) / 8 := min_le_right _ _
  linarith

end JainFirst.Pairwise.GraphTrace
