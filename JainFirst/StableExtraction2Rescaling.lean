module

public import JainFirst.StableExtractionReparametrize
public import TauCeti.Analysis.Hofer
import Mathlib.Topology.Sequences

/-!
# Hofer normalization on a closed source

Hofer's lemma is applied in the complete metric space given by the closed source.
It therefore also applies at boundary points: no extension of a within derivative
across the boundary is used. The normalized distance to the disc boundary has a
subsequence with a finite limit or tends to infinity. Only the latter alternative
is possible when the concentration point lies in the open disc.

These are geometric rescaling statements. They do not assert convergence of the
rescaled maps or the existence of a bubble.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.StableExtraction

/-- Hofer normalization for a continuous nonnegative function on a closed planar source.
The scale tends to zero, the normalized radius tends to infinity, and the original
relative balls shrink to the point of concentration. -/
theorem exists_normalized_scales_on_closedSource {S : Set ℂ} (hS : IsClosed S)
    {ϕ : ℕ → ℂ → ℝ} (hϕ : ∀ n, ContinuousOn (ϕ n) S)
    (hϕ₀ : ∀ n z, z ∈ S → 0 ≤ ϕ n z)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ S) (hz₀ : z₀ ∈ S)
    (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ ϕ n (z n)) atTop atTop) :
    ∃ (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      (∀ n, c n ∈ S) ∧ (∀ n, 0 < ε n) ∧ Tendsto c atTop (𝓝 z₀) ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n * ϕ n (c n) = 1 ∧
        ∀ y ∈ S, dist (c n) y ≤ ε n * R n → ε n * ϕ n y ≤ 2 := by
  have : CompleteSpace S := hS.completeSpace_coe
  let x (n : ℕ) : S := ⟨z n, hz n⟩
  let x₀ : S := ⟨z₀, hz₀⟩
  have hx : Tendsto x atTop (𝓝 x₀) := tendsto_subtype_rng.2 hlim
  obtain ⟨c, ρ, hρ, hc, hρ₀, hρtop, hball⟩ := exists_tendsto_hofer
    (X := S) (ϕ := fun n y ↦ ϕ n y) one_pos
    (fun n ↦ (hϕ n).domRestrict.continuousOn)
    (fun n y _ ↦ hϕ₀ n y y.2) hx hblow
  let N (n : ℕ) := max 1 (ϕ n (c n))
  have hN (n : ℕ) : 0 < N n := lt_max_of_lt_left one_pos
  have hctop : Tendsto (fun n ↦ ϕ n (c n)) atTop atTop :=
    tendsto_atTop_mono' atTop (hball.mono fun n hn ↦ hn.1) hblow
  have hNtop : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right _ _) hctop
  refine ⟨fun n ↦ c n, fun n ↦ (N n)⁻¹, fun n ↦ ρ n * N n,
    fun n ↦ (c n).2, fun n ↦ inv_pos.2 (hN n),
    tendsto_subtype_rng.1 hc, tendsto_inv_atTop_zero.comp hNtop, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono
      (fun n ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) (hρ n).le) hρtop
  · exact hρ₀.congr fun n ↦ by field_simp [(hN n).ne']
  · filter_upwards [hball, hctop.eventually_ge_atTop 1] with n hn hcn
    have hNeq : N n = ϕ n (c n) := max_eq_right hcn
    refine ⟨by rw [← hNeq, inv_mul_cancel₀ (hN n).ne'], fun y hy hyd ↦ ?_⟩
    have hd : dist (c n) (⟨y, hy⟩ : S) ≤ ρ n := by
      have heq : (N n)⁻¹ * (ρ n * N n) = ρ n := by field_simp [(hN n).ne']
      simpa only [Subtype.dist_eq, heq] using hyd
    have hb := hn.2 ⟨y, hy⟩ hd
    change ϕ n y ≤ 2 * ϕ n (c n) at hb
    rw [← hNeq] at hb
    calc
      (N n)⁻¹ * ϕ n y ≤ (N n)⁻¹ * (2 * N n) :=
        mul_le_mul_of_nonneg_left hb (inv_pos.2 (hN n)).le
      _ = 2 := by field_simp [(hN n).ne']

/-- A blow-up of embedded within derivatives on the closed disc has normalized
relative balls, including when their centres approach the boundary. -/
theorem exists_normalized_scales_of_disc_derivative_blowup
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : ℕ → ℂ → W} (hu : ∀ n, ContDiffOn ℝ 1 (u n) Floer.closedDisc)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ Floer.closedDisc)
    (hz₀ : z₀ ∈ Floer.closedDisc) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ (u n) Floer.closedDisc (z n)‖)
      atTop atTop) :
    ∃ (c : ℕ → ℂ) (ε R : ℕ → ℝ),
      (∀ n, c n ∈ Floer.closedDisc) ∧ (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (u n) Floer.closedDisc (c n)‖ = 1 ∧
        ∀ y ∈ Floer.closedDisc, dist (c n) y ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (u n) Floer.closedDisc y‖ ≤ 2 := by
  have huniq : UniqueDiffOn ℝ Floer.closedDisc :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact nonempty_ball.2 one_pos)
  exact exists_normalized_scales_on_closedSource isClosed_closedBall
    (fun n ↦ ((hu n).continuousOn_fderivWithin huniq le_rfl).norm)
    (fun _ _ _ ↦ norm_nonneg _) hz hz₀ hlim hblow

/-- A nonnegative sequence has a subsequence converging to a finite nonnegative
number, or tends to infinity along a strict subsequence. -/
theorem exists_subseq_finite_or_infinite {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ b ≥ 0, Tendsto (a ∘ σ) atTop (𝓝 b)) ∨
        Tendsto (a ∘ σ) atTop atTop) := by
  by_cases ht : Tendsto a atTop atTop
  · exact ⟨id, strictMono_id, Or.inr ht⟩
  · rw [Filter.tendsto_atTop] at ht
    push Not at ht
    obtain ⟨b, hb⟩ := ht
    have hf : ∃ᶠ n in atTop, a n ∈ Icc 0 b := by
      exact hb.mono fun n hn ↦ ⟨ha n, hn.le⟩
    obtain ⟨c, hc, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq' hf
    exact ⟨σ, hσ, Or.inl ⟨c, hc.1, hlim⟩⟩

/-- The boundary/interior scale dichotomy is governed by distance to the boundary
divided by the rescaling factor, rather than by the location of the limiting centre alone. -/
theorem exists_disc_rescaling_dichotomy {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hc : ∀ n, c n ∈ Floer.closedDisc) (hε : ∀ n, 0 < ε n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ b ≥ 0, Tendsto (fun n ↦ (1 - ‖c (σ n)‖) / ε (σ n)) atTop (𝓝 b)) ∨
        Tendsto (fun n ↦ (1 - ‖c (σ n)‖) / ε (σ n)) atTop atTop) := by
  exact exists_subseq_finite_or_infinite fun n ↦
    div_nonneg (sub_nonneg.2 (mem_closedBall_zero_iff.1 (hc n))) (hε n).le

/-- When the boundary recedes to infinity at the rescaling scale, every fixed
rescaled closed ball eventually lies in the original disc. -/
theorem eventually_mapsTo_rescaled_ball_disc {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n)
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop atTop) (R : ℝ) :
    ∀ᶠ n in atTop, MapsTo (fun w ↦ c n + ε n • w)
      (closedBall (0 : ℂ) R) Floer.closedDisc := by
  filter_upwards [hgap.eventually_ge_atTop R] with n hn w hw
  have hR : ε n * R ≤ 1 - ‖c n‖ := by
    simpa only [mul_comm] using (le_div_iff₀ (hε n)).1 hn
  apply mem_closedBall_zero_iff.2
  calc
    ‖c n + ε n • w‖ ≤ ‖c n‖ + ‖ε n • w‖ := norm_add_le _ _
    _ = ‖c n‖ + ε n * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (hε n).le]
    _ ≤ ‖c n‖ + ε n * R :=
      add_le_add_right (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (hε n).le) _
    _ ≤ 1 := by linarith

/-- A finite normalized boundary distance forces the limiting centre to lie on the
boundary. The converse need not hold: centres can approach the boundary much more
slowly than the rescaling factors tend to zero. -/
theorem mem_discBoundary_of_finite_rescaled_distance
    {c : ℕ → ℂ} {z₀ : ℂ} {ε : ℕ → ℝ} {b : ℝ}
    (hc : Tendsto c atTop (𝓝 z₀)) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0))
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop (𝓝 b)) :
    z₀ ∈ Floer.discBoundary := by
  have hg : Tendsto (fun n ↦ 1 - ‖c n‖) atTop (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (hε _).ne', mul_zero] using hgap.mul hε₀
  have heq : 1 - ‖z₀‖ = 0 := tendsto_nhds_unique (hc.norm.const_sub 1) hg
  exact mem_sphere_zero_iff_norm.2 (by linarith)

/-- Interior concentration admits a strict subsequence on which every fixed
rescaled ball is eventually contained in the original disc. -/
theorem exists_interior_rescaling_subseq
    {c : ℕ → ℂ} {z₀ : ℂ} {ε : ℕ → ℝ}
    (hD : ∀ n, c n ∈ Floer.closedDisc) (hz₀ : z₀ ∈ Floer.openDisc)
    (hc : Tendsto c atTop (𝓝 z₀)) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n ↦ (1 - ‖c (σ n)‖) / ε (σ n)) atTop atTop ∧
      ∀ R : ℝ, ∀ᶠ n in atTop, MapsTo (fun w ↦ c (σ n) + ε (σ n) • w)
        (closedBall (0 : ℂ) R) Floer.closedDisc := by
  obtain ⟨σ, hσ, hfinite | hinfinite⟩ := exists_disc_rescaling_dichotomy hD hε
  · obtain ⟨b, -, hb⟩ := hfinite
    have hboundary := mem_discBoundary_of_finite_rescaled_distance
      (hc.comp hσ.tendsto_atTop) (fun n ↦ hε (σ n)) (hε₀.comp hσ.tendsto_atTop) hb
    have hnorm := mem_sphere_zero_iff_norm.1 hboundary
    exact ((mem_ball_zero_iff.1 hz₀).ne hnorm).elim
  · exact ⟨σ, hσ, hinfinite,
      fun R ↦ eventually_mapsTo_rescaled_ball_disc (fun n ↦ hε (σ n)) hinfinite R⟩

/-- A C¹ limit of maps with derivative norm one at their normalization points
is nonconstant. Convergence of values alone would not justify this conclusion. -/
theorem not_constant_of_normalized_derivative_limit
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : ℕ → ℂ → W} {v : ℂ → W} {S : Set ℂ} {z : ℂ} {p : ℕ → ℂ}
    (hz : z ∈ S)
    (hder : Tendsto (fun n ↦ fderivWithin ℝ (u n) S (p n)) atTop
      (𝓝 (fderivWithin ℝ v S z)))
    (hnorm : ∀ᶠ n in atTop, ‖fderivWithin ℝ (u n) S (p n)‖ = 1) :
    ¬ ∃ q, EqOn v (fun _ ↦ q) S := by
  have hnorm' : ‖fderivWithin ℝ v S z‖ = 1 :=
    tendsto_nhds_unique hder.norm
      (tendsto_const_nhds.congr' (hnorm.mono fun n hn ↦ hn.symm))
  rintro ⟨q, hq⟩
  have hD : fderivWithin ℝ v S z = 0 := by
    rw [fderivWithin_congr hq (hq hz)]
    exact fderivWithin_const_apply (𝕜 := ℝ) (s := S) (x := z) q
  rw [hD, norm_zero] at hnorm'
  exact zero_ne_one hnorm'

end JainFirst.StableExtraction
