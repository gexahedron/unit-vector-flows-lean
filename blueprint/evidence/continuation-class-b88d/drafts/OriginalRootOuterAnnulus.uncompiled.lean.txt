module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentOuterRay

/-! Retain the uniform annular witness from the original outer-ray diagonal.
The selector, outer radius, smaller hole and original maps are shared. This
also controls moving probes above the hole, including probes comparable
to or larger than the chosen outer radius. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000

/-- The original compact-annulus diagonal, with its uniform witness retained.
The hole is smaller than the outer radius on the same strict selector. -/
theorem exists_compact_neck_outer_annulus_refinement
    {M : Type*} [MetricSpace M] {u : ℕ → ℂ → M} {v : ℂ → M}
    {H : Set ℂ} (hH : IsClosed H) {q : ℂ} {r : ℝ} (hr : 0 < r)
    (hVal : TendstoLocallyUniformlyOn u v atTop ((H ∩ ball q r) \ {q}))
    {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 q)) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (ρ κ : ℕ → ℝ), StrictMono τ ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, 0 < κ n) ∧ Tendsto κ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ κ n / ρ n) atTop (𝓝 0) ∧
      (∀ n, dist (c (τ n)) q < κ n) ∧
      Tendsto (fun n ↦ ε (τ n) / ρ n) atTop (𝓝 0) ∧
      ∀ n z, z ∈ (closedBall q (r/2) ∩ H) \ ball q (κ n) →
        dist (v z) (u (τ n) z) < 1 / ((n : ℝ)+1) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let ρ (n : ℕ) := (r/4)*δ n
  have hρ (n : ℕ) : 0 < ρ n := mul_pos (by linarith) (hδ n)
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by simpa only [mul_zero] using hδ₀.const_mul (r/4)
  let κ (n : ℕ) := ρ n*δ n/4
  have hκ (n : ℕ) : 0 < κ n := div_pos (mul_pos (hρ n) (hδ n)) (by norm_num)
  let K (n : ℕ) := (closedBall q (r/2) ∩ H) ∩ (ball q (κ n))ᶜ
  have hK (n : ℕ) : IsCompact (K n) :=
    ((isCompact_closedBall _ _).inter_right hH).inter_right isOpen_ball.isClosed_compl
  have hKW (n : ℕ) : K n ⊆ (H ∩ ball q r) \ {q} := by
    intro z hz
    refine ⟨⟨hz.1.2,mem_ball.2 ((mem_closedBall.1 hz.1.1).trans_lt (half_lt_self hr))⟩,?_⟩
    intro h
    have he : z = q := mem_singleton_iff.1 h
    exact hz.2 (he ▸ mem_ball_self (hκ n))
  have hClose (n : ℕ) : ∀ᶠ m in atTop, ∀ z ∈ K n, dist (v z) (u m z) < δ n := by
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hK n)).1
      (hVal.mono (hKW n))
    exact Metric.tendstoUniformlyOn_iff.1 hu _ (hδ n)
  have hSmall (n : ℕ) : ∀ᶠ m in atTop, dist (c m) q < κ n ∧
      ε m < ρ n * δ n ∧ ∀ z ∈ K n, dist (v z) (u m z) < δ n := by
    exact ((hc.eventually (ball_mem_nhds q (hκ n))).and
      ((hε₀.eventually (Iio_mem_nhds (mul_pos (hρ n) (hδ n)))).and (hClose n)))
  obtain ⟨τ,hτ,hS⟩ := extraction_forall_of_eventually hSmall
  have hκ₀ : Tendsto κ atTop (𝓝 0) := by
    simpa only [κ,zero_mul,zero_div] using (hρ₀.mul hδ₀).div_const (4 : ℝ)
  have hκρ : Tendsto (fun n ↦ κ n / ρ n) atTop (𝓝 0) := by
    have hh := hδ₀.div_const (4 : ℝ)
    rw [zero_div] at hh
    refine hh.congr fun n ↦ ?_
    exact ((div_right_comm (ρ n * δ n) 4 (ρ n)).trans
      (congrArg (fun t : ℝ ↦ t / 4)
        (mul_div_cancel_left₀ (δ n) (hρ n).ne'))).symm
  have hRatio : Tendsto (fun n ↦ ε (τ n) / ρ n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (hε (τ n)).le (hρ n).le)
      (fun n ↦ ((div_lt_iff₀ (hρ n)).2
        ((hS n).2.1.trans_eq (mul_comm (ρ n) (δ n)))).le) hδ₀
  refine ⟨τ,ρ,κ,hτ,hρ,hρ₀,hκ,hκ₀,hκρ,(fun n ↦ (hS n).1),hRatio,?_⟩
  intro n z hz
  exact (hS n).2.2 z hz

/-- Every further strict moving probe approaching the filled point and
remaining outside the retained hole has the original filled value. The
probe need not be negligible relative to the selected outer radius. -/
theorem compact_neck_outer_annulus_probe_tendsto
    {M : Type*} [MetricSpace M] {u : ℕ → ℂ → M} {v : ℂ → M}
    {H : Set ℂ} {q : ℂ} {r : ℝ} (hr : 0 < r)
    (hFilled : ContinuousWithinAt v H q)
    {τ : ℕ → ℕ} {κ : ℕ → ℝ}
    (hClose : ∀ n z, z ∈ (closedBall q (r/2) ∩ H) \ ball q (κ n) →
      dist (v z) (u (τ n) z) < 1 / ((n : ℝ)+1))
    {ν : ℕ → ℕ} (hν : StrictMono ν) {z : ℕ → ℂ}
    (hz : Tendsto z atTop (𝓝 q)) (hzH : ∀ᶠ n in atTop, z n ∈ H)
    (hOutside : ∀ᶠ n in atTop, κ (ν n) ≤ dist (z n) q) :
    Tendsto (fun n ↦ u (τ (ν n)) (z n)) atTop (𝓝 (v q)) := by
  have hv : Tendsto (fun n ↦ v (z n)) atTop (𝓝 (v q)) :=
    hFilled.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz,hzH⟩)
  have hKz : ∀ᶠ n in atTop,
      z n ∈ (closedBall q (r/2) ∩ H) \ ball q (κ (ν n)) := by
    filter_upwards [hz.eventually (ball_mem_nhds q (half_pos hr)),hzH,hOutside]
      with n hBall hHn hOut
    exact ⟨⟨mem_closedBall.2 (mem_ball.1 hBall).le,hHn⟩,
      fun hIn ↦ (not_lt_of_ge hOut) (mem_ball.1 hIn)⟩
  have hDist : Tendsto (fun n ↦ dist (v (z n)) (u (τ (ν n)) (z n)))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hν.tendsto_atTop)
    filter_upwards [hKz] with n hn
    exact (hClose (ν n) (z n) hn).le
  exact tendsto_of_tendsto_of_dist hv hDist

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_neck_outer_annulus_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_neck_outer_annulus_refinement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_neck_outer_annulus_probe_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_neck_outer_annulus_probe_tendsto
