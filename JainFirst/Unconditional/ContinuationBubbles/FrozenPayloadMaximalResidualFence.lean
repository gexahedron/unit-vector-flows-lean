module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalResidual

/-! Native source-fenced maximality. The maximizer is selected only
among genuine source charts, so a subsequent residual argument does
not have to guess physical half-plane anchors for the chosen charts. -/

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
  {δ₀ : ℝ} {N₀ N : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}


/-- The maximal candidate is required to be a literal finite packing of
whole-plane and signed half-plane physical charts. Every competing
packing has to carry the same independent original-source property. -/
def FrozenPayloadFencedPackingCardMaximal
    (Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀) (g : FrozenPayloadRootGap D' p lo hi K)
    (N : ℕ) : Prop :=
  ∀ N' (P' : PhysicalAffinePacking u g.η N') (Q' : FrozenPayloadPackingTrimmed D' p lo hi K P'),
    Nonempty (FrozenPayloadTrimmedPackingRetains Q₀ Q') →
    (∀ j, NativeAffineSourceFence (P'.center j) (P'.scale j) (P'.domain j)) → N' ≤ N

/-- The actual seed charts and all future competitors remain native
source-fenced. The common gap and original energy bound bound the size
of this finite enlargement without replacing its curves or marks. -/
theorem exists_maximal_fenced_frozen_payload_packing
    (Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀) (g : FrozenPayloadRootGap D' p lo hi K)
    (seedFence : ∀ j, NativeAffineSourceFence (P₀.center j) (P₀.scale j) (P₀.domain j))
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    ∃ (N : ℕ) (P : PhysicalAffinePacking u g.η N) (Q : FrozenPayloadPackingTrimmed D' p lo hi K P),
      Nonempty (FrozenPayloadTrimmedPackingRetains Q₀ Q) ∧ N₀ ≤ N ∧
      (∀ j, NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j)) ∧
      FrozenPayloadFencedPackingCardMaximal Q₀ g N := by
  let Admissible (N : ℕ) (P : PhysicalAffinePacking u g.η N) :=
    ∃ Q : FrozenPayloadPackingTrimmed D' p lo hi K P,
      Nonempty (FrozenPayloadTrimmedPackingRetains Q₀ Q) ∧
        ∀ j, NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j)
  have hSeed : Admissible N₀ (P₀.rebase (fun j ↦
    (g.universal (Q₀.root j) (Q₀.terminal j).payload (Q₀.terminal j).confined).trans_eq
      (Q₀.terminal j).area)) :=
    ⟨Q₀.rebase g,⟨FrozenPayloadTrimmedPackingRetains.rebaseSeed Q₀ g⟩,seedFence⟩
  obtain ⟨N,P,⟨Q,hRet,hFence⟩,hSize,hMax⟩ :=
    exists_maximal_physical_affine_packing g.positive hB₀ hB Admissible _ hSeed
  exact ⟨N,P,Q,hRet,hSize,hFence,fun N' P' Q' hQ' hF' ↦ hMax N' P' ⟨Q',hQ',hF'⟩⟩

/-- A true signed half-plane child preserves the admissibility of every
old chart after one common strict original refinement. -/
theorem FrozenPayloadFencedPackingCardMaximal.no_insert_on_original_refinement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    (hMax : FrozenPayloadFencedPackingCardMaximal Q₀ g N)
    (oldFence : ∀ j, NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j))
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (root : ι)
    (child : NativeTrimmedPayloadChart u (P.subsequence ∘ ρ)
      (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence child.center child.scale child.domain)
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
  obtain ⟨P',Q',hSeq,_,hKeep,hc,hr,hS,_,_,_⟩ := Qr.appendAtRoot g root child Z hKeepZ hChildZ hPair
  let iota : Fin N₀ ↪ Fin (N+1) :=
    ⟨fun j ↦ (Rr.indices j).castSucc, fun i j h ↦ Rr.indices.injective (Fin.castSucc_inj.1 h)⟩
  have hRetain : FrozenPayloadTrimmedPackingRetains Q₀ Q' :=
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
      exact (oldFence j).refine ρ
  exact Nat.not_succ_le_self N (hMax (N+1) P' Q' ⟨hRetain⟩ hFence)

theorem FrozenPayloadFencedPackingCardMaximal.no_positive_residual_on_native_complement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    (hMax : FrozenPayloadFencedPackingCardMaximal Q₀ g N)
    (oldFence : ∀ j, NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j))
    (root : ι) (C : NativeTrimmedPayloadChart u P.subsequence (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (U : ℕ → Set R2) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ C.domain \ (C.exceptional : Set ℂ)) :
    ¬ ∃ η > 0, ∀ᶠ n in atTop, η ≤ ∫ z in
      physicalBubbleFootprint (C.center n) (C.scale n) B ∩ nativeComplementOfGrowingPackingTests P m U n,
      continuationDensity D (u (P.subsequence n)).map z := by
  rintro ⟨η,hη,hCharge⟩
  obtain ⟨ρ,hρ,hPair⟩ := exists_original_insertion_of_residual_compact_test
    g Q oldFence root C newFence (nativeComplementOfGrowingPackingTests P m U) hm
    (Eventually.of_forall fun _ ↦ Set.disjoint_sdiff_right) hB hBS hη hCharge
  let C' := C.refine ρ hρ
  let Z' : Fin (N+1) → Finset ℂ := Fin.lastCases C.exceptional P.attachment
  exact FrozenPayloadFencedPackingCardMaximal.no_insert_on_original_refinement
    g Q R hMax oldFence ρ hρ root C' (newFence.refine ρ) Z'
    (fun j ↦ by rw [show Z' j.castSucc = P.attachment j from Fin.lastCases_castSucc ..])
    (by change C.exceptional ⊆ Z' (Fin.last N); rw [show Z' (Fin.last N) = C.exceptional from Fin.lastCases_last ..]) hPair

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_maximal_fenced_frozen_payload_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_maximal_fenced_frozen_payload_packing

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadFencedPackingCardMaximal.no_insert_on_original_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadFencedPackingCardMaximal.no_insert_on_original_refinement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadFencedPackingCardMaximal.no_positive_residual_on_native_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadFencedPackingCardMaximal.no_positive_residual_on_native_complement

