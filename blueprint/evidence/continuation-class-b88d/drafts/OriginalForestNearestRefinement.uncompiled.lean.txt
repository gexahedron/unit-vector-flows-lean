module

public import JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOriginalExtraction
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine

/-! Strict original selection preserves the actual nearest-source forest.

The root, payload and literal parent map stay unchanged. Only the
original sequence, centers, scales and their readbacks are composed.
The converse ancestor implication uses the existing original chart-pair
classification, so a new subsequence limit is not silently treated as
an original-clock ancestor. The boundary labels may be moving.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N} {roots : ι → NativeBubbleRootDatum form}

/-- Refining the original packing retains the exact root, bubble and
parent functions together with their genuine nearest-source rows. -/
theorem NativeForestNearestRows.exists_original_refinement
    {F : MatchedNativeBubbleForest P roots} (hNearest : NativeForestNearestRows F)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ F' : MatchedNativeBubbleForest (P.refineOriginal τ hτ) roots,
      F'.root = F.root ∧ HEq F'.bubble F.bubble ∧ F'.parent = F.parent ∧
        NativeForestNearestRows F' := by
  let F' : MatchedNativeBubbleForest (P.refineOriginal τ hτ) roots := {
    root := F.root
    bubble := F.bubble
    domain_exact := F.domain_exact
    curve_exact := F.curve_exact
    parent := F.parent
    parent_site := by
      intro i j z h
      obtain ⟨hz,hdom,hroot,hcenter,hscale⟩ := F.parent_site h
      exact ⟨hz,hdom,hroot,hcenter.comp hτ.tendsto_atTop,hscale.refine hτ⟩
    parent_match := F.parent_match
    root_match := F.root_match
  }
  refine ⟨F',rfl,HEq.rfl,rfl,?_⟩
  constructor
  · intro i hi hNew
    obtain ⟨j,hj⟩ := hNew
    exact hNearest.no_ancestor i hi
      ⟨j,(nativeAffineParent_refineOriginal_iff P hτ i j).1 hj⟩
  · intro i j z hij
    exact (immediateNativeAncestor_refineOriginal_iff P hτ i j).2
      (hNearest.nearest i j z hij)

/-- The same refinement also retains all actual original map readbacks
and the tree at every original root. No replacement forest is selected:
its original root, payload and parent data are kept by the output
equalities, while nearest rows survive on the refined original clock. -/
theorem OriginalRescaledMatchedBubbleTrees.exists_original_nearest_refinement
    (T : OriginalRescaledMatchedBubbleTrees P roots)
    (hNearest : NativeForestNearestRows T.forest)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ T' : OriginalRescaledMatchedBubbleTrees (P.refineOriginal τ hτ) roots,
      T'.forest.root = T.forest.root ∧ HEq T'.forest.bubble T.forest.bubble ∧
        T'.forest.parent = T.forest.parent ∧ NativeForestNearestRows T'.forest := by
  obtain ⟨F',hRoot,hBubble,hParent,hRows⟩ := hNearest.exists_original_refinement τ hτ
  let T' : OriginalRescaledMatchedBubbleTrees (P.refineOriginal τ hτ) roots := {
    forest := F'
    maps i := (T.maps i).refine hτ
    every_root := by
      intro r
      obtain ⟨i,hi,hr⟩ := T.every_root r
      refine ⟨i,?_,?_⟩
      · rw [hParent]
        exact hi
      · rw [hRoot]
        exact hr
  }
  exact ⟨T',hRoot,hBubble,hParent,hRows⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.exists_original_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.exists_original_refinement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalRescaledMatchedBubbleTrees.exists_original_nearest_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalRescaledMatchedBubbleTrees.exists_original_nearest_refinement
