module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.ExteriorMass

/-! Scale-correct gradient estimate on the actual insertion neck,
without assuming that its image already stays in a target chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Only the original mean-value estimate for the actual strip equation and
the true captured native energy enter the no-escape gradient bound. -/
theorem discAnnularGradientSmall_of_capturedMass
    (u : ℕ → Strip D input output) (e : M → W) (p : ℂ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hCapture : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ,
      S ⊆ (closedBall p (ε n * R))ᶜ → (∫ z in S,(u n).complexDensity z) < η)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hMV : ∀ n z, z ∈ complexStrip → ∀ r > (0 : ℝ), r ≤ 1 / 4 →
      r ^ 2 + (∫ y in ball z r ∩ complexStrip, (u n).complexDensity y) < δ →
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ^ 2 ≤
        C / r ^ 2 * (r ^ 2 + ∫ y in ball z r ∩ complexStrip, (u n).complexDensity y))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ complexStrip,
      2 * ε n * R ≤ dist z p → dist z p ≤ b →
      dist z p * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ < κ := by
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
  obtain ⟨R,hR,hMass⟩ := hCapture t ht
  refine ⟨b,hb,hb1,R,hR,hMass.mono fun n hn z hz hzR hzb ↦ ?_⟩
  let ρ := dist z p
  have hrp := mul_pos (hε n) hR
  have hρ : 0 < ρ := by
    change 2 * ε n * R ≤ ρ at hzR
    nlinarith only [hzR,hrp]
  have hρb : ρ ≤ b := hzb
  have hρ2 : ρ ^ 2 ≤ t := by nlinarith only [hρb,hρ,hb,hb2]
  have hsub : ball z (ρ / 4) ∩ complexStrip ⊆ (closedBall p (ε n * R))ᶜ := by
    intro w hw h
    have hW := mem_closedBall.1 h
    have hNear : dist z w < ρ / 4 := by simpa only [dist_comm] using mem_ball.1 hw.1
    have hT : ρ ≤ dist z w + dist w p := dist_triangle z w p
    have hRρ : 2 * ε n * R ≤ ρ := hzR
    linarith only [hW,hNear,hT,hRρ,hρ]
  let m := ∫ y in ball z (ρ / 4) ∩ complexStrip, (u n).complexDensity y
  have hE : m < t := hn _ hsub
  have hSmall : (ρ / 4)^2 + m < δ := by nlinarith only [hρ2,hE,ht,htδ,hδ]
  have h := hMV n z hz (ρ / 4) (by positivity) (by linarith only [hρb,hb1]) hSmall
  have hScaled :
      (ρ * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖) ^ 2 ≤ 32 * C * t := by
    have hrq : 0 < (ρ / 4) ^ 2 := by positivity
    have hh := (le_div_iff₀ hrq).1 (show
        ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ^ 2 ≤
      C * ((ρ / 4)^2 + m) / ((ρ / 4)^2) from by
          simpa only [div_mul_eq_mul_div] using h)
    have hTwo : C * ((ρ / 4)^2 + m) ≤ C * (2 * t) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hρ2,hE,ht]) hC.le
    nlinarith only [hh,hTwo]
  change ρ * _ < κ
  nlinarith [mul_nonneg hC.le ht.le]

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.discAnnularGradientSmall_of_capturedMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.discAnnularGradientSmall_of_capturedMass
