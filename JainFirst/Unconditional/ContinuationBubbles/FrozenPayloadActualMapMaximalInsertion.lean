module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal

/-! Native append preserves the actual closed-source map convergence
of old and new signed affine charts, on the same original selector. -/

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
theorem FrozenPayloadActualMapPackingCardMaximal.no_insert_on_original_refinement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (root : ι)
    (child : NativeTrimmedPayloadChart u (P.subsequence ∘ ρ)
      (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence child.center child.scale child.domain)
    (newShape : NativePhysicalChartShape child.center child.scale child.domain)
    (newMap : NativePhysicalAffineMapReadback u (P.subsequence ∘ ρ)
      child.center child.scale child.map child.domain child.exceptional)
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
  obtain ⟨P',Q',hSeq,hAttachments,hKeep,hc,hr,hS,hMap,hRoot,_⟩ := Qr.appendAtRoot g root child Z hKeepZ hChildZ hPair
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
      exact (oldActual.shapes.anchors.fence j).refine ρ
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
      exact (oldActual.shapes.anchors.anchor j).refine hρ
  have hShape (j : Fin (N+1)) : NativePhysicalChartShape (P'.center j) (P'.scale j) (P'.domain j) := by
    induction j using Fin.lastCases with
    | last =>
      rw [hc,hr,hS]
      exact newShape
    | cast j =>
      rw [(hKeep j).1,(hKeep j).2.1,(hKeep j).2.2.1]
      exact (oldActual.shapes.shape j).refine hρ
  have hRead (j : Fin (N+1)) : NativePhysicalAffineMapReadback u P'.subsequence
      (P'.center j) (P'.scale j) (P'.map j) (P'.domain j) (P'.attachment j) := by
    rw [hSeq,hAttachments]
    induction j using Fin.lastCases with
    | last =>
      rw [hc,hr,hS,hMap]
      exact newMap.enlarge_exceptions hChildZ
    | cast j =>
      rw [(hKeep j).1,(hKeep j).2.1,(hKeep j).2.2.1,(hKeep j).2.2.2.1]
      exact ((oldActual.maps j).refine hρ).enlarge_exceptions (hKeepZ j)
  exact Nat.not_succ_le_self N (hMax (N+1) P' Q' hRetain ⟨⟨⟨⟨hFence,hAnchor⟩,hShape⟩,hRead⟩⟩)

theorem FrozenPayloadActualMapPackingCardMaximal.no_positive_residual_on_native_complement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (root : ι) (C : NativeTrimmedPayloadChart u P.subsequence (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (newShape : NativePhysicalChartShape C.center C.scale C.domain)
    (newMap : NativePhysicalAffineMapReadback u P.subsequence C.center C.scale C.map C.domain C.exceptional)
    (newAnchor : NativeAffineRootAnchor (a (level root) ∘ R.select) C.center C.scale (p root))
    (U : ℕ → Set R2) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ C.domain \ (C.exceptional : Set ℂ)) :
    ¬ ∃ η > 0, ∀ᶠ n in atTop, η ≤ ∫ z in
      physicalBubbleFootprint (C.center n) (C.scale n) B ∩ nativeComplementOfGrowingPackingTests P m U n,
      continuationDensity D (u (P.subsequence n)).map z := by
  rintro ⟨η,hη,hCharge⟩
  obtain ⟨ρ,hρ,hPair⟩ := exists_original_insertion_of_residual_compact_test
    g Q oldActual.shapes.anchors.fence root C newFence (nativeComplementOfGrowingPackingTests P m U) hm
    (Eventually.of_forall fun _ ↦ Set.disjoint_sdiff_right) hB hBS hη hCharge
  let C' := C.refine ρ hρ
  let Z' : Fin (N+1) → Finset ℂ := Fin.lastCases C.exceptional P.attachment
  exact FrozenPayloadActualMapPackingCardMaximal.no_insert_on_original_refinement
    g Q R hMax oldActual ρ hρ root C' (newFence.refine ρ) (newShape.refine hρ)
    (newMap.refine hρ) (newAnchor.refine hρ) Z'
    (fun j ↦ by rw [show Z' j.castSucc = P.attachment j from Fin.lastCases_castSucc ..])
    (by change C.exceptional ⊆ Z' (Fin.last N); rw [show Z' (Fin.last N) = C.exceptional from Fin.lastCases_last ..]) hPair


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_insert_on_original_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_insert_on_original_refinement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_positive_residual_on_native_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_positive_residual_on_native_complement

