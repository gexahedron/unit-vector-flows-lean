module

public import JainFirst.StripCompactnessRescaling
import TauCeti.Analysis.Complex.Conformal.Area
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Separated affine bubble footprints

Compact rescaled windows give measurable native source footprints. Distinct
limiting centres separate such footprints. For nested scales, deleting a fixed
neighbourhood of the child node from the parent window separates the parent
footprint from the entire bounded child window.
-/

public noncomputable section

open Complex Filter Function Metric Set
open MeasureTheory TauCeti
open scoped Topology

namespace JainFirst.StripCompactness

/-- A bounded rescaled source window viewed in the original complex source. -/
def affineFootprint (c : ℂ) (ε : ℝ) (K : Set ℂ) : Set ℂ :=
  (fun z ↦ c + ε • z) '' K

/-- Every compact rescaled window has a compact, hence measurable, footprint. -/
theorem isCompact_affineFootprint {K : Set ℂ} (hK : IsCompact K) (c : ℂ) (ε : ℝ) :
    IsCompact (affineFootprint c ε K) :=
  hK.image (continuous_const.add (continuous_id.const_smul ε))

/-- Compact source windows have Borel measurable footprints, also at zero scale. -/
theorem measurableSet_affineFootprint {K : Set ℂ} (hK : IsCompact K) (c : ℂ) (ε : ℝ) :
    MeasurableSet (affineFootprint c ε K) :=
  (isCompact_affineFootprint hK c ε).measurableSet

/-- Exact mass transport to the original footprint. Applying this to the native
zero-extended density gives the actual strip energy on an affine bubble window. -/
theorem integral_affineFootprint {K : Set ℂ} (hK : MeasurableSet K)
    (c : ℂ) {ε : ℝ} (hε : ε ≠ 0) (f : ℂ → ℝ) :
    (∫ z in affineFootprint c ε K, f z) =
      ∫ z in K, ε ^ 2 * f (c + ε • z) := by
  have hd (z : ℂ) : HasDerivAt (fun w : ℂ ↦ c + ε • w) (ε : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (ε : ℂ)).const_add c
  have hi : Injective (fun z : ℂ ↦ c + ε • z) :=
    fun x y h ↦ smul_right_injective ℂ hε (add_left_cancel h)
  rw [affineFootprint, integral_image_eq_integral_norm_deriv_sq_smul
    (fun z _ ↦ (hd z).differentiableAt) hK hi.injOn]
  exact setIntegral_congr_fun hK fun z _ ↦ by
    rw [(hd z).deriv, norm_real, Real.norm_eq_abs, sq_abs]
    rfl

private theorem eventually_footprint_subset_ball
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {c₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 c₀)) (hε : Tendsto ε atTop (𝓝 0))
    {K : Set ℂ} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, affineFootprint (c n) (ε n) K ⊆ ball c₀ r := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hsmall : Tendsto (fun n ↦ dist (c n) c₀ + |ε n| * R) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 hc).add ((hε.abs).mul_const R)
  filter_upwards [hsmall.eventually (gt_mem_nhds hr)] with n hn z hz
  obtain ⟨w, hw, rfl⟩ := hz
  apply mem_ball.2
  calc
    dist (c n + ε n • w) c₀ ≤ dist (c n) c₀ + ‖ε n • w‖ := by
      simpa only [dist_eq_norm, add_sub_right_comm, norm_neg] using
        norm_add_le (c n - c₀) (ε n • w)
    _ ≤ dist (c n) c₀ + |ε n| * R := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact mem_closedBall_zero_iff.1 (hR hw)
    _ < r := hn

/-- Bounded windows shrinking to different limiting centres are eventually
disjoint in the original source. The windows can meet a boundary line. -/
theorem eventually_disjoint_affineFootprints
    {c d : ℕ → ℂ} {ε η : ℕ → ℝ} {c₀ d₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀)) (hne : c₀ ≠ d₀)
    (hε : Tendsto ε atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    {K T : Set ℂ} (hK : IsCompact K) (hT : IsCompact T) :
    ∀ᶠ n in atTop,
      Disjoint (affineFootprint (c n) (ε n) K) (affineFootprint (d n) (η n) T) := by
  let r := dist c₀ d₀ / 3
  have hr : 0 < r := div_pos (dist_pos.2 hne) (by norm_num)
  have hballs : Disjoint (ball c₀ r) (ball d₀ r) := by
    apply disjoint_left.2
    intro z hz hz'
    have h := dist_triangle c₀ z d₀
    have h₁ := mem_ball.1 hz
    have h₂ := mem_ball.1 hz'
    have hpos := dist_pos.2 hne
    rw [dist_comm z c₀] at h₁
    dsimp only [r] at h₁ h₂
    linarith
  filter_upwards [eventually_footprint_subset_ball hc hε hK hr,
    eventually_footprint_subset_ball hd hη hT hr] with n hn hm
  exact hballs.mono hn hm

/-- A punctured parent window is disjoint from a child footprint when the latter
lies strictly inside the deleted node neighbourhood in parent coordinates. -/
theorem disjoint_nested_affineFootprints {c d a : ℂ} {ε η R r : ℝ}
    (hε : ε ≠ 0) {K T : Set ℂ}
    (hK : ∀ z ∈ K, r ≤ dist z a) (hT : T ⊆ closedBall (0 : ℂ) R)
    (hsmall : ‖ε⁻¹ • (d - c) - a‖ + |η / ε| * R < r) :
    Disjoint (affineFootprint c ε K) (affineFootprint d η T) := by
  apply disjoint_left.2
  rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
  have hxval : x = ε⁻¹ • (d - c) + (η / ε) • y := by
    have h := congrArg (fun w : ℂ ↦ ε⁻¹ • (w - c)) (hxz.trans hyz.symm)
    simpa only [add_sub_cancel_left, smul_add, smul_smul, inv_mul_cancel₀ hε,
      one_smul, add_sub_right_comm, div_eq_inv_mul] using h
  have hdist : dist x a < r := by
    rw [hxval, dist_eq_norm, add_sub_right_comm]
    calc
      ‖ε⁻¹ • (d - c) - a + (η / ε) • y‖ ≤
          ‖ε⁻¹ • (d - c) - a‖ + ‖(η / ε) • y‖ := norm_add_le _ _
      _ ≤ ‖ε⁻¹ • (d - c) - a‖ + |η / ε| * R := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact mem_closedBall_zero_iff.1 (hT hy)
      _ < r := hsmall
  exact hdist.not_ge (hK x hx)

/-- Separation of nested scales yields eventual disjointness after puncturing
the parent at the limiting child node. The deletion radius is fixed first. -/
theorem eventually_disjoint_nested_affineFootprints
    {c d : ℕ → ℂ} {ε η : ℕ → ℝ} {a : ℂ}
    (hε : ∀ n, ε n ≠ 0)
    (hcentre : Tendsto (fun n ↦ (ε n)⁻¹ • (d n - c n)) atTop (𝓝 a))
    (hscale : Tendsto (fun n ↦ η n / ε n) atTop (𝓝 0))
    {K T : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hK : ∀ z ∈ K, r ≤ dist z a) (hT : IsCompact T) :
    ∀ᶠ n in atTop,
      Disjoint (affineFootprint (c n) (ε n) K) (affineFootprint (d n) (η n) T) := by
  obtain ⟨R, hR⟩ := hT.isBounded.subset_closedBall (0 : ℂ)
  have hsmall : Tendsto (fun n ↦
      ‖(ε n)⁻¹ • (d n - c n) - a‖ + |η n / ε n| * R) atTop (𝓝 0) := by
    simpa only [dist_eq_norm, abs_zero, zero_mul, add_zero] using
      (tendsto_iff_dist_tendsto_zero.1 hcentre).add (hscale.abs.mul_const R)
  exact (hsmall.eventually (gt_mem_nhds hr)).mono fun n hn ↦
    disjoint_nested_affineFootprints (hε n) hK hR hn

end JainFirst.StripCompactness
