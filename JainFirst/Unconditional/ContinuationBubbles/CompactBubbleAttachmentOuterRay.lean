module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentReadback

/-! The outer cut may shrink slowly on a strict refinement. This uses
only the actual chart convergence away from the finite puncture,
not convergence at the puncture and not any neck-energy assertion. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000

/-- A diagonal shrinking annulus keeps the child's radius negligible and
preserves the true filled outer value at every fixed positive ray time. -/
theorem exists_compact_neck_outer_ray_refinement
    {M : Type*} [MetricSpace M] {u : ℕ → ℂ → M} {v : ℂ → M}
    {H : Set ℂ} (hH : IsClosed H) {q : ℂ} {r : ℝ} (hr : 0 < r)
    (hFilled : ContinuousWithinAt v H q)
    (hVal : TendstoLocallyUniformlyOn u v atTop ((H ∩ ball q r) \ {q}))
    {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 q)) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hSide : ∀ n (t : ℝ), c n + (t : ℂ) ∈ H) :
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ε (τ n) / ρ n) atTop (𝓝 0) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ u (τ n) (c (τ n) + (ρ n*t : ℝ))) atTop (𝓝 (v q)) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ1 (n : ℕ) : δ n ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simp)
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
  refine ⟨τ,ρ,hτ,hρ,hρ₀,?_,?_⟩
  · exact squeeze_zero (fun n ↦ div_nonneg (hε (τ n)).le (hρ n).le)
      (fun n ↦ ((div_lt_iff₀ (hρ n)).2 ((hS n).2.1.trans_eq (mul_comm (ρ n) (δ n)))).le) hδ₀
  · intro t ht
    let z (n : ℕ) := c (τ n) + (ρ n*t : ℝ)
    have hzH (n : ℕ) : z n ∈ H := hSide (τ n) (ρ n*t)
    have hρt : Tendsto (fun n ↦ ρ n*t) atTop (𝓝 (0 : ℝ)) := by simpa using hρ₀.mul_const t
    have hρtc : Tendsto (fun n ↦ ((ρ n*t : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto _).comp hρt
    have hz : Tendsto z atTop (𝓝 q) := by simpa only [z,Function.comp_apply,add_zero] using (hc.comp hτ.tendsto_atTop).add hρtc
    have hv : Tendsto (fun n ↦ v (z n)) atTop (𝓝 (v q)) :=
      hFilled.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz,Eventually.of_forall hzH⟩)
    have hKz : ∀ᶠ n in atTop, z n ∈ K n := by
      filter_upwards [hδ₀.eventually (Iio_mem_nhds ht.1)] with n hn
      have hcd : dist (c (τ n)) q < κ n := (hS n).1
      have hzt : dist (z n) (c (τ n)) = ρ n*t := by
        simp only [z,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
        exact abs_of_pos (mul_pos (hρ n) ht.1)
      have hρb : ρ n ≤ r/4 := by
        dsimp [ρ]
        exact mul_le_of_le_one_right (by positivity) (hδ1 n)
      have hκb : κ n ≤ ρ n/4 := by
        dsimp [κ]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hρ n).le (hδ1 n)) (by norm_num)
      have hT1 : dist (z n) q ≤ r/2 := by
        calc
          _ ≤ dist (z n) (c (τ n)) + dist (c (τ n)) q := dist_triangle ..
          _ ≤ _ := by rw [hzt]; linarith [mul_le_of_le_one_right (hρ n).le ht.2]
      refine ⟨⟨mem_closedBall.2 hT1,hzH n⟩,?_⟩
      have hh := dist_triangle (z n) q (c (τ n))
      rw [hzt,dist_comm q (c (τ n))] at hh
      have hlt := mul_lt_mul_of_pos_left hn (hρ n)
      change ¬ dist (z n) q < ρ n * δ n / 4
      have hprod : 0 < ρ n * δ n := mul_pos (hρ n) (hδ n)
      exact not_lt.2 (by dsimp only [κ] at hcd; linarith) 
    have hDist : Tendsto (fun n ↦ dist (v (z n)) (u (τ n) (z n))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hδ₀
      filter_upwards [hKz] with n hn
      exact ((hS n).2.2 _ hn).le
    exact tendsto_of_tendsto_of_dist hv hDist

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_neck_outer_ray_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_neck_outer_ray_refinement
