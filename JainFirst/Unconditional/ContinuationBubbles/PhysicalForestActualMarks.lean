module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestFourNecks
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOriginalExtraction

/-! The no-neck analytic arguments can return direct equalities of
the actual marked values. When this is done, no synthetic sequence
of test points has to be manufactured to assemble the forest. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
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

/-- Direct mark equalities proved by the four physically distinct
no-neck arguments assemble the actual rescaled curves and jets on the
given common original subsequence, with no change to the original sites. -/
theorem exists_original_rescalings_of_actual_neck_marks
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (actual : FrozenPayloadPackingActualMaps level a R)
    (hSeed : Surjective Q₀.root)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (filled : ι → M)
    (hRoot : ∀ i, (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) →
      (Q.terminal i).payload.attachmentValue = filled (Q.root i))
    (hPlane : ∀ i j z, PhysicalNearestNeck P i j z →
      (actual.shapes.shape i).edge = none → (actual.shapes.shape j).edge = none →
      (Q.terminal i).payload.attachmentValue = P.map j z)
    (hBoundary : ∀ i j z top, PhysicalNearestNeck P i j z →
      (actual.shapes.shape i).edge = some top → (actual.shapes.shape j).edge = some top →
      z.im = 0 → (Q.terminal i).payload.attachmentValue = P.map j z)
    (hInteriorInDisc : ∀ i j z top, PhysicalNearestNeck P i j z →
      (actual.shapes.shape i).edge = none → (actual.shapes.shape j).edge = some top →
      0 < z.im → (Q.terminal i).payload.attachmentValue = P.map j z)
    (hClearance : ∀ i j z top, PhysicalNearestNeck P i j z →
      (actual.shapes.shape i).edge = none → (actual.shapes.shape j).edge = some top →
      z.im = 0 → (Q.terminal i).payload.attachmentValue = P.map j z) :
    let roots : ι → NativeBubbleRootDatum form := fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩
    ∃ T : OriginalRescaledMatchedBubbleTrees P roots,
      T.forest.root = Q.root ∧ HEq T.forest.bubble (fun i ↦ (Q.terminal i).payload) ∧
      P.subsequence = P₀.subsequence ∘ R.select := by
  let shape := actual.shapes
  have hNeck (i j : Fin N) (z : ℂ) (hj : immediateNativeAncestor P i j) (hz : z ∈ P.attachment j)
      (hlim : Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z)) :
      (Q.terminal i).payload.attachmentValue = P.map j z := by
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
  obtain ⟨F,hF,hMaps⟩ := exists_matched_forest_of_anchored_native_marks Q R shape.anchors
    hOrder hUnique filled hRoot hNeck
  obtain ⟨T,hT,hSeq⟩ := exists_original_rescaled_matched_bubble_trees Q R actual hSeed filled hF
  exact ⟨T,by rw [hT]; exact hF,by rw [hT]; exact hMaps,hSeq⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_original_rescalings_of_actual_neck_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_original_rescalings_of_actual_neck_marks
