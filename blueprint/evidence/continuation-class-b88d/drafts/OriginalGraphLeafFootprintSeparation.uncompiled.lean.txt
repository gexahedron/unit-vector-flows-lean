module

public import JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows
public import JainFirst.Unconditional.ContinuationBubbles.FootprintBudget

/-! Distinct graph leaves of the actual nearest-source forest are distant
in the original signed chart geometry. Hence every fixed bounded family
of their native tests has simultaneously disjoint physical footprints
on the same original clock. No moving-radius assertion is made. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M ρ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N} {roots : ρ → NativeBubbleRootDatum form}
  {F : MatchedNativeBubbleForest P roots}

/-- A geometric attaching direction between two graph leaves would
produce a recorded direct child of one of those same leaves. The
remaining actual chart-pair alternative is signed-scale separation. -/
theorem NativeForestNearestRows.graph_leaf_pair_distant
    (h : NativeForestNearestRows F) {i j : Fin N} (hij : i ≠ j)
    (hi : ∀ child : Fin N, ∀ site : ℂ, F.parent child ≠ some (i,site))
    (hj : ∀ child : Fin N, ∀ site : ℂ, F.parent child ≠ some (j,site)) :
    Tendsto (fun n ↦ dist (P.center i n) (P.center j n) /
      max |P.scale i n| |P.scale j n|) atTop atTop := by
  rcases P.pair i j hij with hD | ⟨site,hSite,hAt,hSmall⟩ | ⟨site,hSite,hAt,hSmall⟩
  · exact hD
  · obtain ⟨child,hChild⟩ := h.exists_direct_child_at_represented_puncture
      i hSite j hAt hSmall
    exact (hi child site hChild).elim
  · obtain ⟨child,hChild⟩ := h.exists_direct_child_at_represented_puncture
      j hSite i hAt hSmall
    exact (hj child site hChild).elim

/-- For any fixed bounded native tests, one original-clock tail gives
pairwise disjoint complex and real physical footprints for every
distinct pair of actual graph leaves. No disjointness is assumed. -/
theorem NativeForestNearestRows.eventually_disjoint_fixed_graph_leaf_tests
    (h : NativeForestNearestRows F) (A : Fin N → Set ℂ)
    (hA : ∀ i, Bornology.IsBounded (A i)) :
    ∀ᶠ n in atTop, ∀ i j : Fin N,
      (∀ child : Fin N, ∀ site : ℂ, F.parent child ≠ some (i,site)) →
      (∀ child : Fin N, ∀ site : ℂ, F.parent child ≠ some (j,site)) →
      i ≠ j →
      Disjoint (affineFootprint (P.center i n) (P.scale i n) (A i))
        (affineFootprint (P.center j n) (P.scale j n) (A j)) ∧
      Disjoint (physicalBubbleFootprint (P.center i n) (P.scale i n) (A i))
        (physicalBubbleFootprint (P.center j n) (P.scale j n) (A j)) := by
  classical
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  by_cases hi : ∀ child : Fin N, ∀ site : ℂ, F.parent child ≠ some (i,site)
  · by_cases hj : ∀ child : Fin N, ∀ site : ℂ, F.parent child ≠ some (j,site)
    · by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ _ hNe ↦ (hNe hij).elim
      · have hDist := h.graph_leaf_pair_distant hij hi hj
        exact (affineFootprint_disjoint_distant_eventually (hA i) (hA j) hDist).mono
          fun _ hSep _ _ _ ↦ ⟨hSep,physicalBubbleFootprint_disjoint hSep⟩
    · exact Eventually.of_forall fun _ _ hFalse _ ↦ (hj hFalse).elim
  · exact Eventually.of_forall fun _ hFalse _ _ ↦ (hi hFalse).elim

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.graph_leaf_pair_distant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.graph_leaf_pair_distant

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.eventually_disjoint_fixed_graph_leaf_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.eventually_disjoint_fixed_graph_leaf_tests
