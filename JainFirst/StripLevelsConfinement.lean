module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Sequences

/-!
# Whole-neck confinement near a single chord

A continuous path lying in small neighbourhoods of a separated family cannot switch
between the family members. Applied in the uniform metric on continuous time slices,
this controls every point of a neck, independently of its length. A compactness lemma
also gives the small-slice input for constant chords from compact target images and
closed boundary conditions. No strip equation or compactness theorem is assumed here.
-/

public noncomputable section

open Filter Metric Set
open scoped Topology

namespace JainFirst.StripCompactness

variable {M C : Type*} [MetricSpace M]

/-- A continuous interval path uniformly close to a separated family remains close to
the same family member as its first endpoint. The interval length plays no role. -/
theorem whole_interval_near_one_chord {w : ℝ → M} {x : C → M} {c₀ : C}
    {a b ε : ℝ} (hε : 0 < ε) (hw : ContinuousOn w (Icc a b))
    (hsep : ∀ c, c ≠ c₀ → 3 * ε ≤ dist (x c₀) (x c))
    (hstart : dist (w a) (x c₀) < ε)
    (hnear : ∀ s ∈ Icc a b, ∃ c, dist (w s) (x c) < ε) :
    ∀ s ∈ Icc a b, dist (w s) (x c₀) < ε := by
  intro s hs
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have hdist : ContinuousOn (fun r ↦ dist (w r) (x c₀)) (Icc a s) :=
    continuous_dist.comp_continuousOn ((hw.mono hsub).prodMk continuousOn_const)
  have hsmall : dist (w s) (x c₀) < 2 * ε := by
    by_contra! hlarge
    obtain ⟨r, hr, heq⟩ := intermediate_value_Icc hs.1 hdist
      ⟨by linarith, hlarge⟩
    dsimp only at heq
    obtain ⟨c, hc⟩ := hnear r (hsub hr)
    by_cases he : c = c₀
    · subst c
      linarith
    · have htri := dist_triangle (x c₀) (w r) (x c)
      rw [dist_comm (x c₀) (w r), heq] at htri
      linarith [hsep c he]
  obtain ⟨c, hc⟩ := hnear s hs
  by_cases he : c = c₀
  · simpa only [he] using hc
  · have htri := dist_triangle (x c₀) (w s) (x c)
    rw [dist_comm (x c₀) (w s)] at htri
    linarith [hsep c he]

/-- Whole-neck control in the uniform metric controls every time of every neck slice.
The chord family may consist of nonconstant Hamiltonian chords. -/
theorem whole_neck_near_one_chord {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {w : ℝ → C(T, M)} {x : C → C(T, M)} {c₀ : C} {a b ε : ℝ}
    (hε : 0 < ε) (hw : ContinuousOn w (Icc a b))
    (hsep : ∀ c, c ≠ c₀ → 3 * ε ≤ dist (x c₀) (x c))
    (hstart : ∀ t, dist (w a t) (x c₀ t) < ε)
    (hnear : ∀ s ∈ Icc a b, ∃ c, ∀ t, dist (w s t) (x c t) < ε) :
    ∀ s ∈ Icc a b, ∀ t, dist (w s t) (x c₀ t) < ε := by
  have h := whole_interval_near_one_chord hε hw hsep
    ((ContinuousMap.dist_lt_iff hε).2 hstart)
    (fun s hs ↦ (hnear s hs).imp fun c hc ↦ (ContinuousMap.dist_lt_iff hε).2 hc)
  exact fun s hs ↦ (ContinuousMap.dist_lt_iff hε).1 (h s hs)

/-- Confinement in a tube around a chord implies confinement in any chart containing
that tube. In particular the conclusion covers the entire intervening rectangle. -/
theorem whole_neck_mapsTo_chart {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {w : ℝ → C(T, M)} {x : C → C(T, M)} {c₀ : C} {a b ε : ℝ} {U : Set M}
    (hε : 0 < ε) (hw : ContinuousOn w (Icc a b))
    (hsep : ∀ c, c ≠ c₀ → 3 * ε ≤ dist (x c₀) (x c))
    (hstart : ∀ t, dist (w a t) (x c₀ t) < ε)
    (hnear : ∀ s ∈ Icc a b, ∃ c, ∀ t, dist (w s t) (x c t) < ε)
    (htube : ∀ t, ball (x c₀ t) ε ⊆ U) :
    ∀ s ∈ Icc a b, ∀ t, w s t ∈ U := by
  intro s hs t
  exact htube t (whole_neck_near_one_chord hε hw hsep hstart hnear s hs t)

/-- A continuous map on the closed time band has the whole-neck conclusion directly,
with the continuity of its family of slices proved by currying. -/
theorem whole_neck_mapsTo_chart_of_continuous {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [LocallyCompactSpace T] (u : C(ℝ × T, M))
    {x : C → C(T, M)} {c₀ : C} {a b ε : ℝ} {U : Set M}
    (hε : 0 < ε) (hsep : ∀ c, c ≠ c₀ → 3 * ε ≤ dist (x c₀) (x c))
    (hstart : ∀ t, dist (u (a, t)) (x c₀ t) < ε)
    (hnear : ∀ s ∈ Icc a b, ∃ c, ∀ t, dist (u (s, t)) (x c t) < ε)
    (htube : ∀ t, ball (x c₀ t) ε ⊆ U) :
    ∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ U :=
  whole_neck_mapsTo_chart hε u.curry.continuous.continuousOn hsep hstart hnear htube

/-- Small paths with endpoints on two closed sets approach their intersection uniformly
when their images lie in a fixed compact target set. This is the compact-target input
for whole-neck confinement at constant chords. -/
theorem exists_small_slice_near_intersection {K L₀ L₁ : Set M}
    (hK : IsCompact K) (hL₀ : IsClosed L₀) (hL₁ : IsClosed L₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K ∩ L₀, ∀ q ∈ K ∩ L₁, dist p q < δ →
      ∃ x ∈ K ∩ L₀ ∩ L₁, dist p x < ε := by
  by_contra! h
  have hbad (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hp q hq hpq hfar using hbad
  obtain ⟨x, hxK, σ, hσ, hlim⟩ := hK.tendsto_subseq (fun n ↦ (hp n).1)
  have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hpqlim : Tendsto (fun n ↦ dist (p (σ n)) (q (σ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hpq (σ n)).le)
      (hzero.comp hσ.tendsto_atTop)
  have hqlim : Tendsto (q ∘ σ) atTop (𝓝 x) :=
    hlim.congr_dist hpqlim
  have hx₀ : x ∈ L₀ := hL₀.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hp (σ n)).2)
  have hx₁ : x ∈ L₁ := hL₁.mem_of_tendsto hqlim (Eventually.of_forall fun n ↦ (hq (σ n)).2)
  have hclose : ∀ᶠ n in atTop, dist (p (σ n)) x < ε :=
    hlim.eventually (Metric.ball_mem_nhds x hε)
  obtain ⟨n, hn⟩ := hclose.exists
  exact not_lt_of_ge (hfar (σ n) x ⟨⟨hxK, hx₀⟩, hx₁⟩) hn

/-- In a compact target, a sufficiently small vertical slice with closed boundary
conditions is uniformly close to one of the given constant chords. The displayed
intersection containment is the exact coverage requirement on the chord family. -/
theorem exists_small_slice_near_constant_chord {K L₀ L₁ : Set M} {x : C → M}
    (hK : IsCompact K) (hL₀ : IsClosed L₀) (hL₁ : IsClosed L₁)
    (hcover : K ∩ L₀ ∩ L₁ ⊆ range x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : ℝ → M, v 0 ∈ K ∩ L₀ → v 1 ∈ K ∩ L₁ →
      (∀ t ∈ Icc (0 : ℝ) 1, dist (v t) (v 0) < δ) →
      ∃ c, ∀ t ∈ Icc (0 : ℝ) 1, dist (v t) (x c) < ε := by
  obtain ⟨d, hd, hsmall⟩ := exists_small_slice_near_intersection hK hL₀ hL₁ (half_pos hε)
  refine ⟨min d (ε / 2), lt_min hd (half_pos hε), fun v hv₀ hv₁ hosc ↦ ?_⟩
  obtain ⟨y, hy, hdist⟩ := hsmall (v 0) hv₀ (v 1) hv₁ (by
    rw [dist_comm]
    exact (hosc 1 (by simp)).trans_le (min_le_left _ _))
  obtain ⟨c, rfl⟩ := hcover hy
  refine ⟨c, fun t ht ↦ ?_⟩
  have h := (hosc t ht).trans_le (min_le_right d (ε / 2))
  exact (dist_triangle (v t) (v 0) (x c)).trans_lt (by linarith)

end JainFirst.StripCompactness
