module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestSourceFence
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximalOrder

/-! An anchored typed maximum already has the analytic curves, exact root
labels and original source incidence. Only physical matching of marks at
nearest necks and at the original filled roots is supplied by neck analysis. -/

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

/-- Turn verified physical mark equalities into the exact attached forest
of the actual anchored packing. In particular, original neck matching
need not separately prove a source-domain or root-label identity. -/
theorem exists_matched_forest_of_anchored_native_marks
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hAnch : FrozenPayloadPackingNativeAnchors level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (filled : ι → M)
    (hRoot : ∀ i, (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) →
      (Q.terminal i).payload.attachmentValue = filled (Q.root i))
    (hNeck : ∀ i j z, immediateNativeAncestor P i j → z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z) →
      (Q.terminal i).payload.attachmentValue = P.map j z) :
    let roots : ι → NativeBubbleRootDatum form := fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩
    ∃ F : MatchedNativeBubbleForest P roots, F.root = Q.root ∧
      HEq F.bubble (fun i ↦ (Q.terminal i).payload) := by
  let roots : ι → NativeBubbleRootDatum form := fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩
  apply exists_matched_native_forest_from_immediate_necks P roots Q.root
    (fun i ↦ (Q.terminal i).payload) (fun i ↦ (Q.terminal i).domain)
    (fun i ↦ (Q.terminal i).readback.symm) hRoot
  intro i j z hj hz hlim
  have hs := hj.1.choose_spec.2.2
  exact ⟨P.ancestor_attachment_in_domain (hAnch.fence j) hs hlim,
    (hAnch.root_eq_of_relative hOrder hUnique hlim hs).symm,
    hNeck i j z hj hz hlim⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_matched_forest_of_anchored_native_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_matched_forest_of_anchored_native_marks
