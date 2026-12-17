module

public import JainFirst.CompactnessG3dSubsequence
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt

/-!
# Local convergence and finite prefixes

These relative-domain lemmas support the boundary derivative estimates. In particular,
restoring a finite prefix never requires uniform analytic bounds for those initial terms.
-/

public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.HigherConvergence

/-- Joint convergence at the limiting index gives equicontinuity after the finite prefix
is restored by continuity of each member. -/
theorem equicontinuousWithinAt_of_joint_tendsto {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y} {S : Set X} {x : X}
    (hx : x ∈ S) {y : Y}
    (h : Tendsto (fun p : ℕ × X ↦ f p.1 p.2) (atTop ×ˢ 𝓝[S] x) (𝓝 y))
    (hf : ∀ n, ContinuousWithinAt (f n) S x) : EquicontinuousWithinAt f S x := by
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
  intro ε hε
  obtain ⟨p, hp, q, hq, hnear⟩ := eventually_prod_iff.1
    (h.eventually (ball_mem_nhds y (half_pos hε)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  have hsmall : ∀ᶠ z in 𝓝[S] x, ∀ n : Fin N, dist (f n x) (f n z) < ε :=
    eventually_all.2 fun n ↦
      ((hf n).tendsto.eventually (ball_mem_nhds _ hε)).mono fun z hz ↦ by
        simpa only [mem_ball, dist_comm] using hz
  filter_upwards [hq, hsmall] with z hz hfz n
  by_cases hn : N ≤ n
  · have hxq := mem_of_mem_nhdsWithin hx hq
    have ha := mem_ball.1 (hnear (hN n hn) hxq)
    have hb := mem_ball.1 (hnear (hN n hn) hz)
    have ht := dist_triangle_right (f n x) (f n z) y
    linarith
  · exact hfz ⟨n, Nat.lt_of_not_ge hn⟩

/-- Equicontinuity of a tail and continuity of every member imply equicontinuity. -/
theorem equicontinuousWithinAt_of_tail {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y} {S : Set X} {x : X}
    {N : ℕ} (h : EquicontinuousWithinAt (fun n ↦ f (n + N)) S x)
    (hf : ∀ n, ContinuousWithinAt (f n) S x) : EquicontinuousWithinAt f S x := by
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at h ⊢
  intro ε hε
  have hs : ∀ᶠ z in 𝓝[S] x, ∀ n : Fin N, dist (f n x) (f n z) < ε :=
    eventually_all.2 fun n ↦
      ((hf n).tendsto.eventually (ball_mem_nhds _ hε)).mono fun z hz ↦ by
        simpa only [mem_ball, dist_comm] using hz
  filter_upwards [h ε hε, hs] with z hz hzs n
  by_cases hn : N ≤ n
  · simpa only [Nat.sub_add_cancel hn] using hz (n - N)
  · exact hzs ⟨n, Nat.lt_of_not_ge hn⟩

/-- Locally uniform convergence to a continuous limit gives joint convergence of values. -/
theorem tendsto_values_of_tendstoLocallyUniformlyOn {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y} {w : X → Y} {S : Set X}
    {x : X} (hx : x ∈ S) (hlim : TendstoLocallyUniformlyOn f w atTop S)
    (hw : ContinuousWithinAt w S x) :
    Tendsto (fun p : ℕ × X ↦ f p.1 p.2) (atTop ×ˢ 𝓝[S] x) (𝓝 (w x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV, hnear⟩ := (Metric.tendstoLocallyUniformlyOn_iff.1 hlim)
    (ε / 2) (half_pos hε) x hx
  have hclose : ∀ᶠ z in 𝓝[S] x, z ∈ V ∧ dist (w z) (w x) < ε / 2 := by
    filter_upwards [hV, hw.tendsto.eventually (ball_mem_nhds _ (half_pos hε))] with z hz hd
    exact ⟨hz, hd⟩
  refine eventually_prod_iff.2 ⟨_, hnear, _, hclose, ?_⟩
  intro n hn z hz
  have ht := dist_triangle (f n z) (w z) (w x)
  linarith [hn z hz.1, hz.2, dist_comm (f n z) (w z)]

end JainFirst.HigherConvergence
