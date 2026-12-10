module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention
public import JainFirst.Unconditional.ContinuationBubbles.FootprintBudget

/-! Physical separation for a frontier in the original nearest forest.

A frontier may contain original internal nodes after their descendant
pieces have been treated. Only incomparability in the ORIGINAL parent
path relation is required. The actual forest, maps, signed scales and
clock are unchanged; no children are deleted to obtain the conclusion.
The resulting common disjointness is for fixed bounded footprints. -/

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

/-- Geometrically attaching charts are comparable by actual recorded
upward parent paths. Two nodes incomparable in those original paths
therefore satisfy the distant-chart alternative, even when either is
an internal node of the original forest. -/
theorem NativeForestNearestRows.path_incomparable_pair_distant
    (h : NativeForestNearestRows F) {i j : Fin N} (hij : i ≠ j)
    (hNoIJ : ¬ Relation.ReflTransGen (Function.swap F.IsParent) i j)
    (hNoJI : ¬ Relation.ReflTransGen (Function.swap F.IsParent) j i) :
    Tendsto (fun n ↦ dist (P.center i n) (P.center j n) /
      max |P.scale i n| |P.scale j n|) atTop atTop := by
  rcases P.pair i j hij with hD | ⟨site,hSite,hAt,hSmall⟩ | ⟨site,hSite,hAt,hSmall⟩
  · exact hD
  · obtain ⟨child,hChild,hPath⟩ := h.exists_direct_child_path_at_represented_puncture
      i hSite j hAt hSmall
    have hEdge : Function.swap F.IsParent child i := ⟨site,hChild⟩
    exact (hNoJI (Relation.ReflTransGen.tail hPath hEdge)).elim
  · obtain ⟨child,hChild,hPath⟩ := h.exists_direct_child_path_at_represented_puncture
      j hSite i hAt hSmall
    have hEdge : Function.swap F.IsParent child j := ⟨site,hChild⟩
    exact (hNoIJ (Relation.ReflTransGen.tail hPath hEdge)).elim

/-- All fixed bounded footprints of an original parent-path antichain
are simultaneously disjoint on one original-clock tail. This includes
frontiers containing internal nodes; it neither prunes the original
forest nor assumes physical separation or disjointness. -/
theorem NativeForestNearestRows.eventually_disjoint_fixed_antichain_tests
    (h : NativeForestNearestRows F) (frontier : Set (Fin N))
    (hAnti : frontier.Pairwise
      (fun i j ↦ ¬ Relation.ReflTransGen (Function.swap F.IsParent) i j))
    (A : Fin N → Set ℂ) (hA : ∀ i ∈ frontier,Bornology.IsBounded (A i)) :
    ∀ᶠ n in atTop,∀ i ∈ frontier,∀ j ∈ frontier,i ≠ j →
      Disjoint (affineFootprint (P.center i n) (P.scale i n) (A i))
        (affineFootprint (P.center j n) (P.scale j n) (A j)) ∧
      Disjoint (physicalBubbleFootprint (P.center i n) (P.scale i n) (A i))
        (physicalBubbleFootprint (P.center j n) (P.scale j n) (A j)) := by
  classical
  have hAll : ∀ᶠ n in atTop,∀ i j : Fin N,
      i ∈ frontier → j ∈ frontier → i ≠ j →
      Disjoint (affineFootprint (P.center i n) (P.scale i n) (A i))
        (affineFootprint (P.center j n) (P.scale j n) (A j)) ∧
      Disjoint (physicalBubbleFootprint (P.center i n) (P.scale i n) (A i))
        (physicalBubbleFootprint (P.center j n) (P.scale j n) (A j)) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hi : i ∈ frontier
    · by_cases hj : j ∈ frontier
      · by_cases hij : i = j
        · exact Eventually.of_forall fun _ _ _ hNe ↦ (hNe hij).elim
        · have hDist := h.path_incomparable_pair_distant hij
            (hAnti hi hj hij) (hAnti hj hi (Ne.symm hij))
          exact (affineFootprint_disjoint_distant_eventually (hA i hi) (hA j hj) hDist).mono
            fun _ hSep _ _ _ ↦ ⟨hSep,physicalBubbleFootprint_disjoint hSep⟩
      · exact Eventually.of_forall fun _ _ hFalse _ ↦ (hj hFalse).elim
    · exact Eventually.of_forall fun _ hFalse _ _ ↦ (hi hFalse).elim
  exact hAll.mono fun _ hn i hi j hj hij ↦ hn i j hi hj hij

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.path_incomparable_pair_distant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.path_incomparable_pair_distant

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.eventually_disjoint_fixed_antichain_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.eventually_disjoint_fixed_antichain_tests
