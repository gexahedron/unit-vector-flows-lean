module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximal

/-! Inserting an actual descendant over its native parent preserves
ordered root anchoring, true source geometry and the fixed energy gap. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ : ℝ} {N₀ N L : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}


/-- A true signed half-plane child preserves the admissibility of every
old chart after one common strict original refinement. -/
theorem FrozenPayloadAnchoredPackingCardMaximal.no_insert_on_original_refinement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hMax : FrozenPayloadAnchoredPackingCardMaximal Q₀ g level a N)
    (oldAnchors : FrozenPayloadPackingNativeAnchors level a R)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (root : ι)
    (child : NativeTrimmedPayloadChart u (P.subsequence ∘ ρ)
      (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence child.center child.scale child.domain)
    (newAnchor : NativeAffineRootAnchor (a (level root) ∘ (R.select ∘ ρ)) child.center child.scale (p root))
    (Z : Fin (N + 1) → Finset ℂ)
    (hKeepZ : ∀ j : Fin N, P.attachment j ⊆ Z j.castSucc)
    (hChildZ : child.exceptional ⊆ Z (Fin.last N))
    (hPair :
      let c : Fin (N+1) → ℕ → ℂ := Fin.lastCases child.center (fun j ↦ P.center j ∘ ρ)
      let r : Fin (N+1) → ℕ → ℝ := Fin.lastCases child.scale (fun j ↦ P.scale j ∘ ρ)
      ∀ i j, i ≠ j → BubbleChartPair c r Z i j) :
    False := by
  let Qr := Q.refineOriginal ρ hρ
  let Rr := R.refineOriginal ρ hρ
  obtain ⟨P',Q',hSeq,_,hKeep,hc,hr,hS,_,hRoot,_⟩ := Qr.appendAtRoot g root child Z hKeepZ hChildZ hPair
  let iota : Fin N₀ ↪ Fin (N+1) :=
    ⟨fun j ↦ (Rr.indices j).castSucc, fun i j h ↦ Rr.indices.injective (Fin.castSucc_inj.1 h)⟩
  let hRetain : FrozenPayloadTrimmedPackingRetains Q₀ Q' :=
    { select := Rr.select
      select_strict := Rr.select_strict
      indices := iota
      original_subsequence := hSeq.trans Rr.original_subsequence
      original_center := fun i ↦ (hKeep (Rr.indices i)).1.trans (Rr.original_center i)
      original_scale := fun i ↦ (hKeep (Rr.indices i)).2.1.trans (Rr.original_scale i)
      original_domain := fun i ↦ (hKeep (Rr.indices i)).2.2.1.trans (Rr.original_domain i)
      original_map := fun i ↦ (hKeep (Rr.indices i)).2.2.2.1.trans (Rr.original_map i)
      original_root := fun i ↦ (hKeep (Rr.indices i)).2.2.2.2.1.trans (Rr.original_root i)
      original_mark := fun i ↦ (hKeep (Rr.indices i)).2.2.2.2.2.trans (Rr.original_mark i) }
  have hFence (j : Fin (N+1)) : NativeAffineSourceFence (P'.center j) (P'.scale j) (P'.domain j) := by
    induction j using Fin.lastCases with
    | last =>
      rw [hc,hr,hS]
      exact newFence
    | cast j =>
      rw [(hKeep j).1,(hKeep j).2.1,(hKeep j).2.2.1]
      exact (oldAnchors.fence j).refine ρ
  have hAnchor (j : Fin (N+1)) : NativeAffineRootAnchor
      (a (level (Q'.root j)) ∘ hRetain.select) (P'.center j) (P'.scale j) (p (Q'.root j)) := by
    change NativeAffineRootAnchor
      (a (level (Q'.root j)) ∘ (R.select ∘ ρ)) (P'.center j) (P'.scale j) (p (Q'.root j))
    induction j using Fin.lastCases with
    | last =>
      rw [hc,hr,hRoot]
      exact newAnchor
    | cast j =>
      rw [(hKeep j).1,(hKeep j).2.1,(hKeep j).2.2.2.2.1]
      exact (oldAnchors.anchor j).refine hρ
  exact Nat.not_succ_le_self N (hMax (N+1) P' Q' hRetain ⟨hFence,hAnchor⟩)

theorem FrozenPayloadAnchoredPackingCardMaximal.no_positive_residual_on_native_complement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hMax : FrozenPayloadAnchoredPackingCardMaximal Q₀ g level a N)
    (oldAnchors : FrozenPayloadPackingNativeAnchors level a R)
    (root : ι) (C : NativeTrimmedPayloadChart u P.subsequence (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (newAnchor : NativeAffineRootAnchor (a (level root) ∘ R.select) C.center C.scale (p root))
    (U : ℕ → Set R2) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ C.domain \ (C.exceptional : Set ℂ)) :
    ¬ ∃ η > 0, ∀ᶠ n in atTop, η ≤ ∫ z in
      physicalBubbleFootprint (C.center n) (C.scale n) B ∩ nativeComplementOfGrowingPackingTests P m U n,
      continuationDensity D (u (P.subsequence n)).map z := by
  rintro ⟨η,hη,hCharge⟩
  obtain ⟨ρ,hρ,hPair⟩ := exists_original_insertion_of_residual_compact_test
    g Q oldAnchors.fence root C newFence (nativeComplementOfGrowingPackingTests P m U) hm
    (Eventually.of_forall fun _ ↦ Set.disjoint_sdiff_right) hB hBS hη hCharge
  let C' := C.refine ρ hρ
  let Z' : Fin (N+1) → Finset ℂ := Fin.lastCases C.exceptional P.attachment
  exact FrozenPayloadAnchoredPackingCardMaximal.no_insert_on_original_refinement
    g Q R hMax oldAnchors ρ hρ root C' (newFence.refine ρ) (newAnchor.refine hρ) Z'
    (fun j ↦ by rw [show Z' j.castSucc = P.attachment j from Fin.lastCases_castSucc ..])
    (by change C.exceptional ⊆ Z' (Fin.last N); rw [show Z' (Fin.last N) = C.exceptional from Fin.lastCases_last ..]) hPair


/-- A true smaller descendant uses its parent's root tag. Its original
anchor follows from its finite signed affine relative centre and
smaller scale; it is not a further analytic premise. -/
theorem FrozenPayloadPackingNativeAnchors.descendant_anchor
    {g : FrozenPayloadRootGap D' p lo hi K}
    {P : PhysicalAffinePacking u g.η N} {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}
    {R : FrozenPayloadTrimmedPackingRetains Q₀ Q} {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (h : FrozenPayloadPackingNativeAnchors level a R) (parent : Fin N)
    {c : ℕ → ℂ} {r : ℕ → ℝ} {q : ℂ}
    (hPoint : Tendsto (fun n ↦ (c n - P.center parent n) / (P.scale parent n : ℂ)) atTop (𝓝 q))
    (hScale : Tendsto (fun n ↦ r n / P.scale parent n) atTop (𝓝 0)) :
    NativeAffineRootAnchor (a (level (Q.root parent)) ∘ R.select) c r (p (Q.root parent)) :=
  (h.anchor parent).child_of_relative (P.scale_nonzero parent) hPoint hScale

/-- The same inherited root on an actual strict original subsequence
requires only the relative geometry of the certified descendant there. -/
theorem FrozenPayloadPackingNativeAnchors.descendant_anchor_refined
    {g : FrozenPayloadRootGap D' p lo hi K}
    {P : PhysicalAffinePacking u g.η N} {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}
    {R : FrozenPayloadTrimmedPackingRetains Q₀ Q} {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (h : FrozenPayloadPackingNativeAnchors level a R) (parent : Fin N) {ρ : ℕ → ℕ} (hρ : StrictMono ρ)
    {c : ℕ → ℂ} {r : ℕ → ℝ} {q : ℂ}
    (hPoint : Tendsto (fun n ↦ (c n - P.center parent (ρ n)) / (P.scale parent (ρ n) : ℂ)) atTop (𝓝 q))
    (hScale : Tendsto (fun n ↦ r n / P.scale parent (ρ n)) atTop (𝓝 0)) :
    NativeAffineRootAnchor (a (level (Q.root parent)) ∘ (R.select ∘ ρ)) c r (p (Q.root parent)) :=
  ((h.anchor parent).refine hρ).child_of_relative
    (hρ.tendsto_atTop.eventually (P.scale_nonzero parent)) hPoint hScale

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredPackingCardMaximal.no_insert_on_original_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredPackingCardMaximal.no_insert_on_original_refinement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredPackingCardMaximal.no_positive_residual_on_native_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredPackingCardMaximal.no_positive_residual_on_native_complement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.descendant_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.descendant_anchor

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.descendant_anchor_refined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.descendant_anchor_refined

