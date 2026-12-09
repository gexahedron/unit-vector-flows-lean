module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestBandAssembly
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal

/-! The extraction interface keeps a simultaneously marked forest,
the original rescaled maps and derivatives, and a tree at every
selected original concentration site. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N L : ℕ}
  {D' : ι → ContinuationData form} {p : ι → ℝ × ℝ} {lo hi K : ι → Set M}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

/-- A forest on actual original rescalings. At least one component
of each root tree is directly attached to the original filled level. -/
structure OriginalRescaledMatchedBubbleTrees
    (P : PhysicalAffinePacking u δ N) (roots : ι → NativeBubbleRootDatum form) where
  forest : MatchedNativeBubbleForest P roots
  maps : ∀ i, NativePhysicalAffineMapReadback u P.subsequence
    (P.center i) (P.scale i) (P.map i) (P.domain i) (P.attachment i)
  every_root : ∀ r, ∃ i, forest.parent i = none ∧ forest.root i = r

/-- If the root seed covered the whole retained concentration set,
the output forest contains a tree at every root. The strict selection,
coordinate functions, and exact original rescaled maps are not re-chosen. -/
theorem exists_original_rescaled_matched_bubble_trees
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (actual : FrozenPayloadPackingActualMaps level a R)
    (hSeed : Surjective Q₀.root) (filled : ι → M)
    {F : MatchedNativeBubbleForest P (fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩)}
    (hRoot : F.root = Q.root) :
    ∃ T : OriginalRescaledMatchedBubbleTrees P (fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩),
      T.forest = F ∧ P.subsequence = P₀.subsequence ∘ R.select := by
  refine ⟨⟨F,actual.maps,?_⟩,rfl,R.original_subsequence⟩
  intro r
  obtain ⟨i,hi⟩ := hSeed r
  obtain ⟨j,hj,hRootj,_⟩ := F.reaches_original_root (R.indices i)
  refine ⟨j,hj,hRootj.trans ?_⟩
  rw [hRoot,R.original_root,hi]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_original_rescaled_matched_bubble_trees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_original_rescaled_matched_bubble_trees
