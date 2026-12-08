module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestAnchored
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalNeckBandChain

/-! Marked values already belong to the chosen physical packing. A further
selection used to establish a neck equality therefore cannot change a
bubble or its mark. Finite-band attachment proofs may be checked on their
own further original selections; the resulting forest retains one common
original packing, with no diagonal re-selection of its maps. -/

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

/-- Matching through finitely many real bands produces a forest on the
unchanged actual packing, even when one obstructing edge needs an
additional strict selection to identify its fixed marked values. -/
theorem exists_matched_forest_of_original_native_neck_bands
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hAnch : FrozenPayloadPackingNativeAnchors level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (filled : ι → M)
    (hRoot : ∀ i, (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ τ)
        (Q.terminal i).payload.attachmentValue (filled (Q.root i))))
    (hNeck : ∀ i j z, immediateNativeAncestor P i j → z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ τ)
        (Q.terminal i).payload.attachmentValue (P.map j z))) :
    let roots : ι → NativeBubbleRootDatum form := fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩
    ∃ F : MatchedNativeBubbleForest P roots, F.root = Q.root ∧
      HEq F.bubble (fun i ↦ (Q.terminal i).payload) := by
  apply exists_matched_forest_of_anchored_native_marks Q R hAnch hOrder hUnique filled
  · intro i hi
    obtain ⟨_,_,⟨C⟩⟩ := hRoot i hi
    exact C.mark_eq
  · intro i j z hj hz hlim
    obtain ⟨_,_,⟨C⟩⟩ := hNeck i j z hj hz hlim
    exact C.mark_eq

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_matched_forest_of_original_native_neck_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_matched_forest_of_original_native_neck_bands
