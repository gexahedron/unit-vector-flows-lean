module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEdgeDispatch
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapesMaximal
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestBandAssembly

/-! A tree can be assembled from four analytic neck arguments. In
particular, the sphere-to-disc interior case and the clearance case
cannot be exchanged; their physical limiting coordinates distinguish them. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N L : ℕ}
  {D' : ι → ContinuationData form} {p : ι → ℝ × ℝ} {lo hi K : ι → Set M}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

def physicalPackedNeckMark
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (i j : Fin N) (z : ℂ) : Prop :=
  ∃ τ : ℕ → ℕ, StrictMono τ ∧ Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ τ)
    (Q.terminal i).payload.attachmentValue (P.map j z))

structure PhysicalNearestNeck {u : ℕ → ContinuationStrip D lower upper input output}
    {δ : ℝ} {N : ℕ} (P : PhysicalAffinePacking u δ N) (i j : Fin N) (z : ℂ) : Prop where
  nearest : immediateNativeAncestor P i j
  puncture : z ∈ P.attachment j
  domain : z ∈ P.domain j
  coordinate : Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ))
    atTop (𝓝 z)

/-- Assemble the full forest interface from physical witnesses. The input
lemmas can prove a mark on further literal subsequences independently; all
output bubbles and their genuine frozen labels still live on the fixed P. -/
theorem exists_matched_forest_of_four_native_necks
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (shape : FrozenPayloadPackingNativeShapes level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (filled : ι → M)
    (hRoot : ∀ i, (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ τ)
        (Q.terminal i).payload.attachmentValue (filled (Q.root i))))
    (hPlane : ∀ i j z, PhysicalNearestNeck P i j z →
      (shape.shape i).edge = none → (shape.shape j).edge = none →
      physicalPackedNeckMark Q i j z)
    (hBoundary : ∀ i j z top, PhysicalNearestNeck P i j z →
      (shape.shape i).edge = some top → (shape.shape j).edge = some top →
      z.im = 0 → physicalPackedNeckMark Q i j z)
    (hInteriorInDisc : ∀ i j z top, PhysicalNearestNeck P i j z →
      (shape.shape i).edge = none → (shape.shape j).edge = some top →
      0 < z.im → physicalPackedNeckMark Q i j z)
    (hClearance : ∀ i j z top, PhysicalNearestNeck P i j z →
      (shape.shape i).edge = none → (shape.shape j).edge = some top →
      z.im = 0 → physicalPackedNeckMark Q i j z) :
    let roots : ι → NativeBubbleRootDatum form := fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩
    ∃ F : MatchedNativeBubbleForest P roots, F.root = Q.root ∧
      HEq F.bubble (fun i ↦ (Q.terminal i).payload) := by
  apply exists_matched_forest_of_original_native_neck_bands Q R shape.anchors hOrder hUnique filled hRoot
  intro i j z hj hz hlim
  obtain ⟨z₀,_,hlim₀,hscale⟩ := hj.1
  have heq : z₀ = z := tendsto_nhds_unique hlim₀ hlim
  subst z₀
  have hzD := P.ancestor_attachment_in_domain (shape.anchors.fence j) hscale hlim
  have hNear : PhysicalNearestNeck P i j z := ⟨hj,hz,hzD,hlim⟩
  rcases native_physical_attachment_cases (shape.shape i) (shape.shape j)
      (P.scale_nonzero j) (shape.anchors.anchor j).2 hj.1 hzD hlim with
    ⟨hiE,hjE⟩ | ⟨top,hiE,hjE,hzE⟩ | ⟨top,hiE,hjE,hzI⟩ | ⟨top,hiE,hjE,hzE⟩
  · exact hPlane i j z hNear hiE hjE
  · exact hBoundary i j z top hNear hiE hjE hzE
  · exact hInteriorInDisc i j z top hNear hiE hjE hzI
  · exact hClearance i j z top hNear hiE hjE hzE

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_matched_forest_of_four_native_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_matched_forest_of_four_native_necks
