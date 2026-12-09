module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsHofer
public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsConcentration
import all JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsConcentration
import all JainFirst.StripBubble2Separation
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.InterBall

/-! Shrinking native parent windows carrying positive mass force the
original derivative to grow even after multiplication by the parent
scale. The Hofer centres therefore attach at the prescribed finite
parent coordinate and the new normalized scale is genuinely smaller. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- Quantitative blow-up in a given shrinking positive-mass seed. A value
off the true domain has zero density and cannot be the selected point. -/
theorem exists_blowup_in_descendant_seed
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs₀ : Tendsto s atTop (𝓝 0))
    {e g : ℕ → ℂ → ℝ} {S : ℕ → Set ℂ} (hOff : ∀ n z, z ∉ S n → e n z = 0)
    {p : ℂ} {η : ℝ} (hη : 0 < η)
    (hMass : ∀ n, η ≤ ∫ z in ball p (s n), e n z)
    (hCap : ∀ A : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ z ∈ ball p (s n), g n z ≤ A → e n z ≤ C) :
    ∃ (τ : ℕ → ℕ) (b : ℕ → ℂ), StrictMono τ ∧
      (∀ n, b n ∈ ball p (s (τ n)) ∩ S (τ n)) ∧ Tendsto b atTop (𝓝 p) ∧
      Tendsto (fun n ↦ g (τ n) (b n)) atTop atTop := by
  choose C hC using fun k : ℕ ↦ hCap (k : ℝ)
  have hspos : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hs₀,Eventually.of_forall hs⟩
  have hvol : Tendsto (fun n ↦ (volume : Measure ℂ) (ball p (s n))) atTop (𝓝 0) := by
    have hν := tendsto_measure_ball_nhdsGT_zero
      (μ := (volume : Measure ℂ)) (z := p)
      ⟨1,one_pos,(measure_ball_lt_top (μ := (volume : Measure ℂ))).ne⟩
    rw [measure_singleton] at hν
    exact (hν.comp hspos).congr fun _ ↦ rfl
  have hev (k : ℕ) : ∀ᶠ n in atTop,
      ∃ z ∈ ball p (s n) ∩ S n, (k : ℝ) < g n z := by
    have hp : 0 < |C k| + 1 := by positivity
    have hε : 0 < ENNReal.ofReal (η/(|C k|+1)) := ENNReal.ofReal_pos.2 (div_pos hη hp)
    filter_upwards [hvol.eventually (gt_mem_nhds hε),hC k] with n hn hCn
    obtain ⟨z,hz,hzE⟩ := exists_lt_of_measure_lt_of_le_setIntegral hp hn (hMass n)
    have hzS : z ∈ S n := by
      by_contra h
      have := hOff n z h
      linarith
    refine ⟨z,⟨hz,hzS⟩,lt_of_not_ge fun h ↦ ?_⟩
    linarith [hCn z hz h,le_abs_self (C k)]
  obtain ⟨τ,hτ,h⟩ := extraction_forall_of_eventually hev
  choose b hb hb' using h
  refine ⟨τ,b,hτ,hb,?_,tendsto_atTop_mono (fun n ↦ (hb' n).le) tendsto_natCast_atTop_atTop⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (mem_ball.1 (hb n).1).le)
    (hs₀.comp hτ.tendsto_atTop)

/-- The common original-source Hofer construction applied to a genuinely
charged descendant seed. The new scale, not just the seed radius, tends
to zero relative to the parent, along one additional strict subsequence. -/
theorem exists_normalized_descendant_from_seed
    {S : Set ℂ} (hS : IsClosed S) {ϕ : ℕ → ℂ → ℝ}
    (hϕ : ∀ n, ContinuousOn (ϕ n) S) (hϕ₀ : ∀ n z, z ∈ S → 0 ≤ ϕ n z)
    {a : ℕ → ℂ} {r : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs₀ : Tendsto s atTop (𝓝 0))
    {e : ℕ → ℂ → ℝ}
    (hOff : ∀ n z, planeRescale (a n) (r n) z ∉ S → e n z = 0)
    {p : ℂ} {η : ℝ} (hη : 0 < η)
    (hMass : ∀ n, η ≤ ∫ z in ball p (s n), e n z)
    (hCap : ∀ A : ℝ, ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ z ∈ ball p (s n), |r n| * ϕ n (planeRescale (a n) (r n) z) ≤ A → e n z ≤ C) :
    ∃ (τ : ℕ → ℕ) (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      StrictMono τ ∧ (∀ n, c n ∈ S) ∧ (∀ n, 0 < ε n) ∧
      Tendsto (fun n ↦ (c n - a (τ n)) / (r (τ n) : ℂ)) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ ε n / |r (τ n)|) atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ ε n * R n / |r (τ n)|) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n * ϕ (τ n) (c n) = 1 ∧
        ∀ y ∈ S, dist (c n) y ≤ ε n * R n → ε n * ϕ (τ n) y ≤ 2 := by
  let pre (n : ℕ) := planeRescale (a n) (r n) ⁻¹' S
  obtain ⟨τ,b,hτ,hb,hbp,hblow⟩ := exists_blowup_in_descendant_seed (S := pre) hs hs₀ hOff hη hMass hCap
  let x (n : ℕ) := planeRescale (a (τ n)) (r (τ n)) (b n)
  have hx (n : ℕ) : x n ∈ S := (hb n).2
  have hp : Tendsto (fun n ↦ (x n - a (τ n)) / (r (τ n) : ℂ)) atTop (𝓝 p) := by
    apply hbp.congr
    intro n
    exact (descendant_centre_readback 0 (a (τ n)) (b n) (hr (τ n))).symm.trans (by
      simp [descendantCentre,x])
  obtain ⟨c,ε,R,hc,hε,hp',hε',hR,hR',hgrad⟩ := exists_hofer_descendant_at_parent_attachment
    hS (fun n ↦ hϕ (τ n)) (fun n ↦ hϕ₀ (τ n)) (fun n ↦ hr (τ n)) hx hp hblow
  exact ⟨τ,c,ε,R,hτ,hc,hε,hp',hε',hR,hR',hgrad⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_blowup_in_descendant_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_blowup_in_descendant_seed

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_normalized_descendant_from_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_normalized_descendant_from_seed
