module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingTrimmedMaximal

/-! A certified actual punctured chart on a common original refinement
contradicts maximality of the root-preserving trimmed packing, when
its source pairs are compatible. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9600000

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

/-- A certified insertion uses the same conditional root data. The real
trace of a disc is therefore on the same actual frozen label, and the
existing charts keep their original terminal maps and marks. -/
theorem FrozenPayloadTrimmedPackingCardMaximal.no_insert_on_original_refinement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    (hMax : FrozenPayloadTrimmedPackingCardMaximal Q₀ g N)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (root : ι)
    (child : NativeTrimmedPayloadChart u (P.subsequence ∘ ρ)
      (D' root) (p root) (lo root) (hi root) (K root))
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
  obtain ⟨P',Q',hSeq,_,hKeep,_,_,_,_,_,_⟩ := Qr.appendAtRoot g root child Z hKeepZ hChildZ hPair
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
  exact Nat.not_succ_le_self N (hMax (N+1) P' Q' ⟨hRetain⟩)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingCardMaximal.no_insert_on_original_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingCardMaximal.no_insert_on_original_refinement
