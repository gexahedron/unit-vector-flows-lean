module

public import JainFirst.Floer.StripDomain
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Confinement on a connected neck, including an infinite exterior neck

Work directly with the compactified strip map. The longitudinal domain may be
any preconnected set, in particular either exterior interval including its
asymptotic endpoint. Thus a genuine endpoint can anchor the comparison; one
does not discard a further tail or estimate its separate energy.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem close_boundaries_near_intersection {M : Type*} [MetricSpace M]
    {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x ∈ L₀, ∀ y ∈ L₁, dist x y < δ → ∃ q ∈ L₀ ∩ L₁, dist x q < r := by
  by_contra! h
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  choose x hx y hy hclose hfar using fun n ↦ h (a n) (ha n)
  obtain ⟨q, hq₀, σ, hσ, hq⟩ := h₀.tendsto_subseq hx
  have haz : Tendsto a atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hd : Tendsto (fun n ↦ dist (x (σ n)) (y (σ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hclose (σ n)).le)
      (haz.comp hσ.tendsto_atTop)
  have hq₁ : q ∈ L₁ := h₁.mem_of_tendsto (hq.congr_dist hd)
    (Eventually.of_forall fun n ↦ hy (σ n))
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hq r hr).exists
  exact (hfar (σ n) q ⟨hq₀, hq₁⟩).not_gt hn

/-- A sufficiently small uniform slice-width bound confines an entire
connected family of slices to the given isolated intersection whenever one
anchor lies close to it. The threshold is independent of the family, the
anchor direction, and the neck length. -/
theorem exists_connectedNeck_confinement_tolerance
    {A M : Type*} [TopologicalSpace A] [MetricSpace M] {L₀ L₁ : Set M}
    (h₀ : IsCompact L₀) (h₁ : IsClosed L₁) (hDisc : IsDiscrete (L₀ ∩ L₁))
    (p : ↥(L₀ ∩ L₁)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ η > 0, ∀ (u : C(A × ChordInterval, M)) (S : Set A)
      (_hConn : IsPreconnected S) (a : A) (_ha : a ∈ S),
      (∀ s ∈ S, u (s, 0) ∈ L₀ ∧ u (s, 1) ∈ L₁) →
      dist (u (a, 0)) p < η →
      (∀ s ∈ S, ∀ t, dist (u (s, t)) (u (s, 0)) < δ) →
      ∀ s ∈ S, ∀ t, dist (u (s, t)) p < ε := by
  obtain ⟨U, hU, hUq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hDisc p p.property
  have hpU : (p : M) ∈ U := by
    have H : (p : M) ∈ ({(p : M)} : Set M) := mem_singleton _
    rw [← hUq] at H
    exact H.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  have hsep (q : M) (hq : q ∈ L₀ ∩ L₁) (hne : q ≠ (p : M)) : r ≤ dist q p := by
    by_contra! h
    have H : q ∈ U ∩ (L₀ ∩ L₁) := ⟨hball h, hq⟩
    rw [hUq, mem_singleton_iff] at H
    exact hne H
  let η := min (ε / 4) (r / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : 4 * η ≤ ε := by linarith only [min_le_left (ε / 4) (r / 4)]
  have hηr : 4 * η ≤ r := by linarith only [min_le_right (ε / 4) (r / 4)]
  obtain ⟨d, hd, hpair⟩ := close_boundaries_near_intersection h₀ h₁ hη
  refine ⟨min d η, lt_min hd hη, η, hη, fun u S hS a ha hB hstart hwidth ↦ ?_⟩
  let g (s : A) := dist (u (s, 0)) (p : M)
  have hg : Continuous g := (u.continuous.comp (continuous_id.prodMk continuous_const)).dist
    continuous_const
  have hgap (s : A) (hs : s ∈ S) : g s < η ∨ 3 * η < g s := by
    obtain ⟨q, hq, hdist⟩ := hpair (u (s, 0)) (hB s hs).1 (u (s, 1)) (hB s hs).2
      (by rw [dist_comm]; exact (hwidth s hs 1).trans_le (min_le_left _ _))
    by_cases h : q = (p : M)
    · subst q
      exact Or.inl hdist
    · right
      have htri := dist_triangle q (u (s, 0)) (p : M)
      rw [dist_comm q (u (s, 0))] at htri
      change dist q (p : M) ≤ dist (u (s, 0)) q + g s at htri
      linarith only [hηr, hsep q hq h, htri, hdist]
  have hSmall (s : A) (hs : s ∈ S) : g s < η := by
    rcases hgap s hs with h | h
    · exact h
    have hG := hS.image g hg.continuousOn
    have hi : 2 * η ∈ g '' S := hG.ordConnected.out (mem_image_of_mem g ha) (mem_image_of_mem g hs)
      ⟨by change dist (u (a, 0)) p ≤ 2 * η; linarith only [hstart, hη], by linarith only [h, hη]⟩
    obtain ⟨z, hz, he⟩ := hi
    rcases hgap z hz with hh | hh <;> linarith only [he, hh, hη]
  intro s hs t
  refine (dist_triangle _ (u (s, 0)) _).trans_lt ?_
  have hw := (hwidth s hs t).trans_le (min_le_right d η)
  change dist (u (s, t)) (u (s, 0)) + g s < ε
  linarith only [hw, hSmall s hs, hη, hηε]

/-- At varying anchored connected cuts, shrinking slice width and the
anchor's convergence force the whole compactified neck to converge. -/
theorem eventually_connectedNeck_close_of_slice_width
    {X A M : Type*} [TopologicalSpace A] [MetricSpace M] {l : Filter X}
    {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁) (hDisc : IsDiscrete (L₀ ∩ L₁))
    (p : ↥(L₀ ∩ L₁)) (u : X → C(A × ChordInterval, M)) (S : X → Set A) (a : X → A)
    (hConn : ∀ᶠ n in l, IsPreconnected (S n) ∧ a n ∈ S n)
    (hB : ∀ᶠ n in l, ∀ s ∈ S n, u n (s, 0) ∈ L₀ ∧ u n (s, 1) ∈ L₁)
    (hStart : Tendsto (fun n ↦ u n (a n, 0)) l (𝓝 (p : M)))
    (hWidth : ∀ δ > 0, ∀ᶠ n in l, ∀ s ∈ S n, ∀ t,
      dist (u n (s, t)) (u n (s, 0)) < δ) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ s ∈ S n, ∀ t, dist (u n (s, t)) p < ε := by
  intro ε hε
  obtain ⟨δ, hδ, η, hη, hclose⟩ :=
    exists_connectedNeck_confinement_tolerance (A := A) h₀ h₁ hDisc p ε hε
  filter_upwards [hConn, hB, Metric.tendsto_nhds.1 hStart η hη, hWidth δ hδ]
    with n hn hb ha hw
  exact hclose (u n) (S n) hn.1 (a n) hn.2 hb ha hw

end JainFirst.Floer
