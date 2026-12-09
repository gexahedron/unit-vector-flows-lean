module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMeanValue
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckFootprint

/-! # Small derivatives on the actual ordinary-stage neck

This applies the previously proved geometric neck engine to the same actual
ordinary-stage critical source, original branes and physical first-disc witness.
No target containment, neck estimate or marked-node identity is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

open PhysicalNeckGeometry

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

include φ in
/-- Uniformly small scaled embedded derivatives on the entire actual
critical neck, with no supplied image-confinement or neck hypothesis. -/
theorem physicalFirstBubble_scaled_gradient_small
    {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
    {u : ℕ → Strip D input output} (P : CriticalBoundaryProfile G u)
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b > 0, ∃ R > 0, ∀ᶠ n in atTop, ∀ z ∈ complexStrip,
      2 * w.scale n * R ≤ dist z (w.center n) → dist z (w.center n) ≤ b →
      dist z (w.center n) *
        ‖fderivWithin ℝ ((sphereProductInclusion (Dart E)) ∘ (P.shiftedSource (w.sub n)).complexMap)
          complexStrip z‖ < κ := by
  obtain ⟨δ, hδ, C, hC, hMV⟩ := ordinaryStage_smallEnergy_complex_derivative φ D stage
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
  obtain ⟨R, hR, hmass⟩ := P.physicalFirstBubble_small_fixed_exterior (φ := φ) w ht
  refine ⟨b, hb, R, hR, hmass.mono fun n hn z hz hzR hzb ↦ ?_⟩
  let ρ := dist z (w.center n)
  have hρ : 0 < ρ := by
    have h := mul_pos (w.scale_pos n) hR
    change 2 * w.scale n * R ≤ ρ at hzR
    nlinarith
  have hρb : ρ ≤ b := hzb
  have hρ2 : ρ ^ 2 ≤ t := by nlinarith
  have hE := hn (ball z (ρ / 4) ∩ complexStrip)
    (inter_subset_left.trans ((PhysicalNeckGeometry.ball_quarter_dist_subset_fixedFootprint_compl w) hR n hzR))
  have hsmall : (ρ / 4) ^ 2 +
      ∫ y in ball z (ρ / 4) ∩ complexStrip, (P.shiftedSource (w.sub n)).complexDensity y < δ := by
    nlinarith
  have h := hMV input output (P.shiftedSource (w.sub n)) hz
    (show 0 < ρ / 4 by positivity) (show ρ / 4 ≤ 1 / 4 by linarith) hsmall
  have htwo : C * ((ρ / 4) ^ 2 +
      ∫ y in ball z (ρ / 4) ∩ complexStrip, (P.shiftedSource (w.sub n)).complexDensity y) ≤
      C * (2 * t) := mul_le_mul_of_nonneg_left (by nlinarith) hC
  have hscaled : (ρ *
      ‖fderivWithin ℝ ((sphereProductInclusion (Dart E)) ∘ (P.shiftedSource (w.sub n)).complexMap)
        complexStrip z‖) ^ 2 ≤ 32 * C * t := by
    nlinarith [h.trans htwo]
  change ρ * _ < κ
  nlinarith [mul_nonneg hC ht.le]


end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
