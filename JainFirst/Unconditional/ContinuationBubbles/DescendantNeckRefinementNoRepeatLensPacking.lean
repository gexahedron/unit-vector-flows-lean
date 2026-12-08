module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLens
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinementHeredity
import Mathlib.Data.Finset.Option

/-! One finite strict diagonal classifies all old charts in the
intermediate lens. Every fixed compact lens test away from the recorded
actual intrusive points lies in the original residual after any fixed
old trim. Larger ancestors are handled by their actual trims. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000

/-- The adjacency premise (smaller than each represented ancestor of
the inner) is inherited by every strict reindexing. A non-ancestor
cannot become an ancestor merely by further refinement. -/
theorem intermediate_lens_ancestor_rates_refine
    {ι : Type*} {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ}
    (inner : ι) {d : ℕ → ℝ} (hr : ∀ j n, r j n ≠ 0)
    (hPairs : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAdjacent : ∀ j p, p ∈ Z j →
      Tendsto (fun n ↦ (c inner n-c j n)/(r j n : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0))
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (i : ι) {p : ℂ}
    (hPt : Tendsto (fun n ↦ (c inner (τ n)-c i (τ n))/(r i (τ n) : ℂ)) atTop (𝓝 p))
    (hSc : Tendsto (fun n ↦ r inner (τ n)/r i (τ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ d (τ n)/r i (τ n)) atTop (𝓝 0) := by
  by_cases hi : inner = i
  · subst i
    have hOne : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      hSc.congr fun n ↦ div_self (hr inner (τ n))
    exact (one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hOne)).elim
  rcases hPairs i hi with hd | ⟨q,hq,hQ,hS⟩ | ⟨q,hq,hQ,hS⟩
  · have hD : Tendsto (fun n ↦ dist (c i (τ n)) (c inner (τ n)) /
        max |r i (τ n)| |r inner (τ n)|) atTop atTop :=
      (hd.comp hτ.tendsto_atTop).congr fun n ↦ by
        simp only [Function.comp_apply]
        rw [dist_comm,max_comm]
    exact (distant_affine_pair_has_no_finite_attachment (fun n ↦ hr i (τ n)) hD hPt).elim
  · exact (inverse_signed_relative_scale_not_both_finite (fun n ↦ hr inner (τ n))
      (fun n ↦ hr i (τ n)) (hS.comp hτ.tendsto_atTop) hSc).elim
  · exact (hAdjacent i q hq hQ hS).comp hτ.tendsto_atTop

/-- One common strict native subsequence accounts for all old charts.
The finite set F consists of actual intrusive old-chart centres in
the intermediate lens. Compact lens windows avoiding F are disjoint
from every fixed compact old trim on that same refined sequence. -/
theorem intermediate_lens_common_old_trim_avoidance
    {ι : Type*} [Fintype ι] (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ)
    (S : ι → Set ℂ) (Z : ι → Finset ℂ) (inner : ι) {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hr : ∀ j n, r j n ≠ 0) (hS : ∀ j, IsClosed (S j))
    (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hPairs : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAdjacent : ∀ j p, p ∈ Z j →
      Tendsto (fun n ↦ (c inner n-c j n)/(r j n : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (points : ι → Option ℂ) (F : Finset ℂ), StrictMono τ ∧
      (∀ j, IntermediateLensOldChart (c inner ∘ τ) (c j ∘ τ) (d ∘ τ) (r j ∘ τ) (Z j) (points j)) ∧
      (∀ z, z ∈ F ↔ ∃ j, points j = some z) ∧
      (∀ B : Set ℂ, IsCompact B → Disjoint B (F : Set ℂ) → ∀ m : ℕ,
        ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c inner (τ n)) (d (τ n)) B)
          (⋃ j, physicalBubbleFootprint (c j (τ n)) (r j (τ n)) (trimmedBubbleDomain (S j) (Z j) m))) := by
  classical
  let P (j : ι) (τ : ℕ → ℕ) := ∃ p : Option ℂ,
    IntermediateLensOldChart (c inner ∘ τ) (c j ∘ τ) (d ∘ τ) (r j ∘ τ) (Z j) p
  have hStep (j : ι) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P j (ψ ∘ ψ') := by
    obtain ⟨ψ',q,hψ',hq⟩ := intermediate_lens_old_chart_subsequence
      (c := fun k ↦ c k ∘ ψ) (r := fun k ↦ r k ∘ ψ) (Z := Z) (d := d ∘ ψ)
      inner j (fun n ↦ hd (ψ n)) (fun k n ↦ hr k (ψ n)) (hInner.comp hψ.tendsto_atTop)
      (fun k hk ↦ (hPairs k hk).refine hψ)
      (fun k _ hpt hlim hsmall ↦ intermediate_lens_ancestor_rates_refine
        inner hr hPairs hAdjacent hψ k hlim hsmall)
    exact ⟨ψ',hψ',q,hq⟩
  obtain ⟨τ,hτ,hAll⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset ι)) (P := P)
    (fun i _ ψ hψ ↦ hStep i ψ hψ)
    (fun _ _ _ _ hρ h ↦ by obtain ⟨q,hq⟩ := h; exact ⟨q,hq.refine hρ⟩)
  choose points hPoints using fun j ↦ hAll j (Finset.mem_univ j)
  let F : Finset ℂ := Finset.univ.biUnion fun j ↦ (points j).toFinset
  have hF (z : ℂ) : z ∈ F ↔ ∃ j, points j = some z := by simp [F,Option.mem_toFinset]
  refine ⟨τ,points,F,hτ,hPoints,hF,?_⟩
  intro B hB hBF m
  have hOne (j : ι) : ∀ᶠ n in atTop,
      Disjoint (affineFootprint (c inner (τ n)) (d (τ n)) B)
        (affineFootprint (c j (τ n)) (r j (τ n)) (trimmedBubbleDomain (S j) (Z j) m)) := by
    have hK := (trimmedBubbleDomain_isCompact (hS j) (Z j) m).isBounded
    have hj := hPoints j
    generalize hChoice : points j = chosen at hj
    rcases hj with ⟨q,hPoint,hScale⟩ | hFar | ⟨q,hq,hPoint,hScale⟩
    · have hq' : q ∉ B := fun hqB ↦ Set.disjoint_left.1 hBF hqB
        ((hF q).2 ⟨j,hChoice⟩)
      obtain ⟨δ,hδ,hDis⟩ := Metric.mem_nhds_iff.1 (hB.isClosed.isOpen_compl.mem_nhds hq')
      exact affineFootprint_disjoint_child_eventually hδ
        (Set.disjoint_left.2 fun _ hb hball ↦ hDis hball hb)
        hK (Eventually.of_forall fun n ↦ (hd (τ n)).ne') hPoint hScale
    · exact affineFootprint_disjoint_distant_eventually hB.isBounded hK hFar
    · exact (affineFootprint_disjoint_child_eventually (by positivity)
        (trimmedBubbleDomain_disjoint_attachment_ball _ _ _ hq) hB.isBounded
        (Eventually.of_forall fun n ↦ hr j (τ n)) hPoint hScale).mono fun _ h ↦ h.symm
  filter_upwards [eventually_all.2 hOne] with n hn
  exact Set.disjoint_iUnion_right.2 fun j ↦ physicalBubbleFootprint_disjoint (hn j)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_ancestor_rates_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_ancestor_rates_refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_common_old_trim_avoidance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_common_old_trim_avoidance
