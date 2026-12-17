module

public import JainFirst.StripBubble2Separation
import all JainFirst.StripBubble2Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Vanishing of integrable mass on escaping translated windows -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Topology

namespace JainFirst.StripCompactness

/-- If the translation escapes in absolute value, each bounded window
eventually avoids every point of any given compact set. -/
theorem eventually_affineFootprint_disjoint_of_abs_tendsto_atTop
    {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ |s n|) atTop atTop)
    {K T : Set ℂ} (hK : IsCompact K) (hT : IsCompact T) :
    ∀ᶠ n in atTop, Disjoint (affineFootprint (s n : ℂ) 1 K) T := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨B, hB⟩ := hT.isBounded.subset_closedBall (0 : ℂ)
  filter_upwards [hs.eventually (eventually_gt_atTop (B + R))] with n hn
  refine disjoint_left.2 ?_
  rintro z ⟨w, hw, rfl⟩ hz
  change (s n : ℂ) + (1 : ℝ) • w ∈ T at hz
  rw [one_smul] at hz
  have hw' : ‖w‖ ≤ R := by simpa using hR hw
  have hz' : ‖(s n : ℂ) + w‖ ≤ B := by simpa using hB hz
  have hb := norm_sub_le ((s n : ℂ) + w) w
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs] at hb
  exact (not_lt_of_ge (hb.trans (add_le_add hz' hw'))) hn

/-- Mass of the same integrable function tends to zero on each compact
window translated to either longitudinal end. -/
theorem tendsto_setIntegral_escapingAffineFootprint
    {f : ℂ → ℝ} (hf : Integrable f)
    {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ |s n|) atTop atTop)
    {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun n ↦ ∫ z in affineFootprint (s n : ℂ) 1 K, f z) atTop (𝓝 0) := by
  let W (n : ℕ) := affineFootprint (s n : ℂ) 1 K
  have hW (n : ℕ) : MeasurableSet (W n) := measurableSet_affineFootprint hK _ _
  have hnorm (n : ℕ) : ∀ᵐ z, ‖(W n).indicator f z‖ ≤ ‖f z‖ :=
    Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ W n
      · simp [indicator_of_mem hz]
      · simp [indicator_of_notMem hz]
  have hpt (z : ℂ) : Tendsto (fun n ↦ (W n).indicator f z) atTop (𝓝 0) := by
    have hz := eventually_affineFootprint_disjoint_of_abs_tendsto_atTop hs hK
      (isCompact_singleton (x := z))
    exact tendsto_const_nhds.congr' (hz.mono fun n hn ↦
      (indicator_of_notMem (fun h ↦ disjoint_left.1 hn h (mem_singleton z)) f).symm)
  have h := tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖)
    (Eventually.of_forall fun n ↦ (hf.indicator (hW n)).aestronglyMeasurable)
    (Eventually.of_forall hnorm) hf.norm (Eventually.of_forall hpt)
  simpa only [integral_indicator (hW _), integral_zero] using h

end JainFirst.StripCompactness
