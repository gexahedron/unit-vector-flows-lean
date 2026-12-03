module

public import JainFirst.Pairwise.TrineHeightCriticalClassMeanValue
import all JainFirst.HamiltonianFirstBubbleData

/-!
# Small scaled derivatives throughout the physical critical neck

The original energy outside a fixed bubble window is small. A relative
ball of radius one quarter of the distance from the physical bubble
centre stays outside that window. The chart-free mean-value estimate
therefore makes the distance times the full embedded derivative
arbitrarily small throughout a fixed outer neighbourhood. Both real
boundary rays and both physical boundary orientations are included.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness.PhysicalFirstBubbleWitness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}
  {u : ℕ → Floer.Strip D input output} {e : M → W}
  {upper : Bool} {z₀ : ℂ} {A : ℝ}

/-- A fixed normalized window has its literal physical radius about
the retained centre, for both signs of the boundary chart. -/
theorem fixedFootprint_dist_center_le
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) (R : ℝ) (n : ℕ)
    {z : ℂ} (hz : z ∈ w.fixedFootprint R n) :
    dist z (w.center n) ≤ w.scale n * R := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hnorm : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx.2
  have hrad := mul_le_mul_of_nonneg_left hnorm (w.scale_pos n).le
  cases w.component with
  | inl s =>
      simpa [PhysicalFirstBubbleComponent.chart, dist_eq_norm, norm_smul,
        Real.norm_eq_abs, abs_of_pos (w.scale_pos n)] using hrad
  | inr d =>
      cases upper <;>
        simpa [PhysicalFirstBubbleComponent.chart, dist_eq_norm, norm_smul,
          Real.norm_eq_abs, sub_sub_cancel_left, abs_of_pos (w.scale_pos n)] using hrad

/-- A quarter-radius source ball about a neck point avoids the actual
fixed bubble footprint. Its intersection with the strip can be taken later. -/
theorem ball_quarter_dist_subset_fixedFootprint_compl
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) {R : ℝ} (hR : 0 < R)
    (n : ℕ) {z : ℂ} (hz : 2 * w.scale n * R ≤ dist z (w.center n)) :
    ball z (dist z (w.center n) / 4) ⊆ (w.fixedFootprint R n)ᶜ := by
  intro y hy hyF
  have hrad := w.fixedFootprint_dist_center_le R n hyF
  have hd : dist y z < dist z (w.center n) / 4 := mem_ball.1 hy
  have hpos : 0 < w.scale n * R := mul_pos (w.scale_pos n) hR
  have htri := dist_triangle z y (w.center n)
  rw [dist_comm z y] at htri
  nlinarith

end JainFirst.StripCompactness.PhysicalFirstBubbleWitness

namespace JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Uniformly small scaled embedded derivatives on the entire actual
critical neck, with no supplied image-confinement or neck hypothesis. -/
theorem physicalFirstBubble_scaled_gradient_small
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b > 0, ∃ R > 0, ∀ᶠ n in atTop, ∀ z ∈ complexStrip,
      2 * w.scale n * R ≤ dist z (w.center n) → dist z (w.center n) ≤ b →
      dist z (w.center n) *
        ‖fderivWithin ℝ (trineSpatialInclusion ∘ (P.shiftedSource (w.sub n)).complexMap)
          complexStrip z‖ < κ := by
  obtain ⟨δ, hδ, C, hC, hMV⟩ := trineHeight_smallEnergy_complex_derivative D
  let t := min (δ / 4) (κ ^ 2 / (64 * (C + 1)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t ≤ δ / 4 := min_le_left _ _
  have htκ : 64 * (C + 1) * t ≤ κ ^ 2 := by
    have h := min_le_right (δ / 4) (κ ^ 2 / (64 * (C + 1)))
    change t ≤ κ ^ 2 / (64 * (C + 1)) at h
    have hmul := (le_div_iff₀ (show 0 < 64 * (C + 1) by positivity)).1 h
    nlinarith
  let b := min (1 / 2) (Real.sqrt t)
  have hb : 0 < b := lt_min (by norm_num) (Real.sqrt_pos.2 ht)
  have hb1 : b ≤ 1 / 2 := min_le_left _ _
  have hb2 : b ^ 2 ≤ t := by
    have h := min_le_right (1 / 2 : ℝ) (Real.sqrt t)
    have hs := Real.sq_sqrt ht.le
    change b ≤ Real.sqrt t at h
    nlinarith [Real.sqrt_nonneg t]
  obtain ⟨R, hR, hmass⟩ := P.physicalFirstBubble_small_fixed_exterior w ht
  refine ⟨b, hb, R, hR, hmass.mono fun n hn z hz hzR hzb ↦ ?_⟩
  let ρ := dist z (w.center n)
  have hρ : 0 < ρ := by
    have h := mul_pos (w.scale_pos n) hR
    change 2 * w.scale n * R ≤ ρ at hzR
    nlinarith
  have hρb : ρ ≤ b := hzb
  have hρ2 : ρ ^ 2 ≤ t := by nlinarith
  have hE := hn (ball z (ρ / 4) ∩ complexStrip)
    (inter_subset_left.trans (w.ball_quarter_dist_subset_fixedFootprint_compl hR n hzR))
  have hsmall : (ρ / 4) ^ 2 +
      ∫ y in ball z (ρ / 4) ∩ complexStrip, (P.shiftedSource (w.sub n)).complexDensity y < δ := by
    nlinarith
  have h := hMV input output (P.shiftedSource (w.sub n)) hz
    (show 0 < ρ / 4 by positivity) (show ρ / 4 ≤ 1 / 4 by linarith) hsmall
  have htwo : C * ((ρ / 4) ^ 2 +
      ∫ y in ball z (ρ / 4) ∩ complexStrip, (P.shiftedSource (w.sub n)).complexDensity y) ≤
      C * (2 * t) := mul_le_mul_of_nonneg_left (by nlinarith) hC
  have hscaled : (ρ *
      ‖fderivWithin ℝ (trineSpatialInclusion ∘ (P.shiftedSource (w.sub n)).complexMap)
        complexStrip z‖) ^ 2 ≤ 32 * C * t := by
    nlinarith [h.trans htwo]
  change ρ * _ < κ
  nlinarith [mul_nonneg hC ht.le]

end JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile
