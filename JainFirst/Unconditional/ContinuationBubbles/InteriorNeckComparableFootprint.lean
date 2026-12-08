module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentEstimate
import all JainFirst.StripBubble2Separation
public import JainFirst.StableExtraction3PlaneRescaling

/-! The original moving probe ball is carried into one fixed compact
window of the comparable-scale punctured plane. No convergence of the
probe direction is required to retain its full native mass. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- The literal source ball of radius a quarter of its distance to the
child centre lies in the fixed comparable-scale annular footprint. -/
theorem interior_neck_probe_ball_subset_affine_footprint
    {c z : ℂ} {d : ℝ} (hd : 0 < d) (hz : ‖z-c‖ = d) :
    ball z (d/4) ⊆ (fun y : ℂ ↦ c+d • y) '' interiorNeckAnnulus 0 (1/2) (3/2) := by
  intro w hw
  let y : ℂ := d⁻¹ • (w-c)
  have hwz : ‖w-z‖ < d/4 := by simpa only [mem_ball,dist_eq_norm] using hw
  have h1 := norm_sub_le_norm_sub_add_norm_sub z w c
  have h2 := norm_sub_le_norm_sub_add_norm_sub w z c
  rw [norm_sub_rev z w,hz] at h1
  rw [hz] at h2
  have hw1 : d/2 ≤ ‖w-c‖ := by linarith
  have hw2 : ‖w-c‖ ≤ (3/2)*d := by linarith
  have hY : y ∈ interiorNeckAnnulus (0 : ℂ) (1/2) (3/2) := by
    change (1/2 : ℝ) ≤ ‖y-0‖ ∧ ‖y-0‖ ≤ 3/2
    rw [sub_zero,show ‖y‖ = ‖w-c‖/d by
      change ‖d⁻¹ • (w-c)‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd.le),div_eq_inv_mul]]
    exact ⟨(le_div_iff₀ hd).2 (by linarith), (div_le_iff₀ hd).2 hw2⟩
  change w ∈ (fun y : ℂ ↦ c+d • y) '' (interiorNeckAnnulus 0 (1/2) (3/2))
  refine ⟨y,hY,?_⟩
  change c + d • (d⁻¹ • (w-c)) = w
  rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  abel

/-- The actual original candidate charge is retained on a compact,
puncture-free annular window after exact affine density pullback. -/
theorem interior_neck_probe_mass_le_fixed_window
    {c z : ℂ} {d : ℝ} (hd : 0 < d) (hz : ‖z-c‖ = d)
    {g : ℂ → ℝ} (hg : Integrable g) (hg₀ : ∀ x, 0 ≤ g x) :
    (∫ w in ball z (d/4),g w) ≤
      ∫ w in interiorNeckAnnulus 0 (1/2) (3/2), d^2 * g (planeRescale c d w) := by
  let Q := interiorNeckAnnulus (0 : ℂ) (1/2) (3/2)
  have hQ : IsCompact Q := isCompact_setOf_le_norm_sub_le _ _ _
  change (∫ w in ball z (d/4),g w) ≤ ∫ w in Q, d^2*g (c + d • w)
  rw [← integral_affineFootprint hQ.measurableSet c hd.ne' g]
  exact setIntegral_mono_set (hg.integrableOn : IntegrableOn g (affineFootprint c d Q))
    (Eventually.of_forall hg₀) (interior_neck_probe_ball_subset_affine_footprint hd hz).eventuallySubset

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.interior_neck_probe_mass_le_fixed_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.interior_neck_probe_mass_le_fixed_window
