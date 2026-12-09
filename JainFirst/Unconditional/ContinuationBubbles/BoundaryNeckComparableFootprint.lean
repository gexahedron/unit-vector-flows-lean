module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShell
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableFootprint
import all JainFirst.StripBubble2Separation

/-! The literal relative boundary probe is carried into the fixed
closed half-annulus away from the collapsed origin. This preserves
its full native mass and does not select a new radius from it. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

/-- The closed relative half-ball fits into the exact comparable affine
image of one fixed closed half-annulus, regardless of direction. -/
theorem boundary_neck_probe_ball_subset_affine_footprint
    {c z : ℂ} (hc : c.im = 0) {d : ℝ} (hd : 0 < d) (hz : ‖z-c‖ = d) :
    boundaryHalfPlane ∩ closedBall z (d/2) ⊆
      (fun y : ℂ ↦ c+d • y) '' boundaryNeckHalfAnnulus 0 (1/2) (3/2) := by
  intro w hw
  let y : ℂ := d⁻¹ • (w-c)
  have hwz : ‖w-z‖ ≤ d/2 := by simpa only [mem_closedBall,dist_eq_norm] using hw.2
  have h1 := norm_sub_le_norm_sub_add_norm_sub z w c
  have h2 := norm_sub_le_norm_sub_add_norm_sub w z c
  rw [norm_sub_rev z w,hz] at h1
  rw [hz] at h2
  have hw1 : d/2 ≤ ‖w-c‖ := by linarith
  have hw2 : ‖w-c‖ ≤ (3/2)*d := by linarith
  have hyIm : 0 ≤ y.im := by
    change 0 ≤ (d⁻¹ • (w-c)).im
    rw [Complex.smul_im,Complex.sub_im,hc,sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hd.le) hw.1
  have hY : y ∈ boundaryNeckHalfAnnulus 0 (1/2) (3/2) := by
    refine ⟨hyIm,?_⟩
    rw [sub_zero,show ‖y‖ = ‖w-c‖/d by
      change ‖d⁻¹ • (w-c)‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le),div_eq_inv_mul]]
    exact ⟨(le_div_iff₀ hd).2 (by linarith), (div_le_iff₀ hd).2 hw2⟩
  refine ⟨y,hY,?_⟩
  change c + d • (d⁻¹ • (w-c)) = w
  rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  abel

theorem boundary_neck_probe_mass_le_fixed_window
    {c z : ℂ} (hc : c.im = 0) {d : ℝ} (hd : 0 < d) (hz : ‖z-c‖ = d)
    {g : ℂ → ℝ} (hg : Integrable g) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ w in boundaryHalfPlane ∩ closedBall z (d/2),g w) ≤
      ∫ w in boundaryNeckHalfAnnulus 0 (1/2) (3/2), d^2 * g (planeRescale c d w) := by
  let Q := boundaryNeckHalfAnnulus 0 (1/2) (3/2)
  have hQ : IsCompact Q := boundaryNeckHalfAnnulus_isCompact _ _ _
  change (∫ w in boundaryHalfPlane ∩ closedBall z (d/2),g w) ≤ ∫ w in Q, d^2*g (c + d • w)
  rw [← integral_affineFootprint hQ.measurableSet c hd.ne' g]
  exact setIntegral_mono_set (hg.integrableOn : IntegrableOn g (affineFootprint c d Q))
    (Eventually.of_forall hg₀)
      (boundary_neck_probe_ball_subset_affine_footprint hc hd hz).eventuallySubset

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundary_neck_probe_mass_le_fixed_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundary_neck_probe_mass_le_fixed_window
