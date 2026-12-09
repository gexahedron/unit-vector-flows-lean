module

public import JainFirst.NativeInterface.V2.SingleComponentCompactGeometry
public import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.Floer.Disc

/-! Quantitative compact control of the two actual centered source tests.
The incoming aperture and outgoing exclusions are independent of the
behavior of bodies not among these incident tests. -/

open Complex Filter Metric Set Topology
open scoped Topology ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

private theorem continuousOn_outputHalfPlane {n : ℕ} (d : Domain n) {K : Set ℂ} (hK : K ⊆ d.surface) :
    ContinuousOn (outputHalfPlaneCoordinate d) K := by
  intro z hz
  exact (contDiffAt_outputHalfPlaneCoordinate
    (d := fun _ : ℂ ↦ d) (z := id) contDiffAt_const contDiffAt_id (hK hz)).continuousAt.continuousWithinAt

/-- Upon dividing the incoming cut by its actual radius, compact source
points have a fixed bounded distance in the limiting output frame. -/
theorem compact_eventually_incoming_cut {n : ℕ} (d : Domain n) (a : ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ d.surface)
    (δ ρ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (hρ : ∀ k, 0 < ρ k)
    (h : Tendsto (fun k ↦ δ k / ρ k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ z ∈ K, δ k * ‖outputHalfPlaneCoordinate d z - (a : ℂ)‖ < ρ k := by
  let f (z : ℂ) := ‖outputHalfPlaneCoordinate d z - (a : ℂ)‖
  have hF : ContinuousOn f K := ((continuousOn_outputHalfPlane d hKS).sub continuousOn_const).norm
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn hF).bddAbove
  let B := max 1 M
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [h.eventually (Iio_mem_nhds (one_div_pos.mpr hB))] with k hk z hz
  have hZ : f z ≤ B := (hM (mem_image_of_mem f hz)).trans (le_max_right _ _)
  have hMul : (δ k / ρ k) * f z < 1 := calc
    _ ≤ (δ k / ρ k) * B := mul_le_mul_of_nonneg_left hZ (div_nonneg (hδ k) (hρ k).le)
    _ < (1 / B) * B := mul_lt_mul_of_pos_right hk hB
    _ = 1 := div_mul_cancel₀ _ hB.ne'
  change δ k * f z < ρ k
  apply (div_lt_one (hρ k)).mp
  rw [mul_div_right_comm]
  exact hMul

/-- The moving outgoing hole excludes no point of a fixed compact set
when its center tends to the limiting puncture and its radius tends to zero. -/
theorem compact_eventually_outgoing_cut {n : ℕ} (d : Domain n) (i : Fin n)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ d.surface)
    (c r : ℕ → ℝ)
    (hC : Tendsto c atTop (𝓝 (finiteCoordinate d i)))
    (hR : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ z ∈ K, r k < ‖outputHalfPlaneCoordinate d z - (c k : ℂ)‖ := by
  by_cases hNon : K.Nonempty
  · let a := finiteCoordinate d i
    let f (z : ℂ) := ‖outputHalfPlaneCoordinate d z - (a : ℂ)‖
    have hF : ContinuousOn f K := ((continuousOn_outputHalfPlane d hKS).sub continuousOn_const).norm
    obtain ⟨z₀,hz₀,hMin⟩ := hK.exists_isMinOn hNon hF
    let b := f z₀
    have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark d (hKS hz₀) i))
    have hMove := (Metric.tendsto_nhds.1 hC (b/2) (half_pos hb))
    filter_upwards [hMove,hR.eventually (Iio_mem_nhds (half_pos hb))] with k hk hr z hz
    have hZ : b ≤ f z := hMin hz
    have hD : ‖(c k : ℂ) - (a : ℂ)‖ < b/2 := by
      rw [← ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      simpa only [Real.dist_eq] using hk
    have hT := dist_triangle (outputHalfPlaneCoordinate d z) (c k : ℂ) (a : ℂ)
    simp only [dist_eq_norm] at hT
    change f z ≤ _ at hT
    linarith
  · exact Eventually.of_forall fun _ _ hz ↦ (hNon ⟨_,hz⟩).elim

end JainFirst.NativeInterface.V2
