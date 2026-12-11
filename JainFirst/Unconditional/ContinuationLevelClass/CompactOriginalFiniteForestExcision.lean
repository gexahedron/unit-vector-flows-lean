module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalReadyParentConvergence
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientReadyCutUpdate
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestPostorderInduction
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionData
public import JainFirst.Floer.CompactControlledEmbeddedRetracts

/-! Actual finite continuous cuts for the original compact forest.
The original parent-junction certificate first restores every ready
parent. Each update invokes the existing geometric cut construction,
and finite postorder induction produces the completed state. No update
callback, completed state, image estimate or class identity is assumed.
Any additional strict clock supplied after the parent clock is retained. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology BigOperators

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData ContinuationRemovable
  StripCompactness ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E]
  {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}

local notation "I" => sphereProductModel (Dart E)
local notation "Target" => (Dart E → UnitSphere)
local notation "Ambient" => (Dart E → Vec3)

namespace CompactOriginalAllSiteExtraction

/-- On the given original parent clock, excise every original node with
the actual continuous cut primitive. An arbitrary extra strict selection
can be inserted before construction. The resulting state retains full
ends, vanishing cap/exterior errors and the literal coefficient-node sum
of the same X/W/A forest. -/
theorem exists_complete_fixed_pair_cut_state
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    (X : CompactOriginalAllSiteExtraction W)
    (hNearest : NativeForestNearestRows X.trees.forest)
    {commonClock : ℕ → ℕ} (hCommon : StrictMono commonClock)
    (hParent : X.chosen.ParentExteriorJunctions X.trees.forest commonClock) :
    ∀ extra : ℕ → ℕ,StrictMono extra →
      ∃ final : ℕ → ℕ,StrictMono final ∧
        Nonempty (CoefficientForestCutState (lo := L₀) (hi := L₁)
          X.chosen.actual X.trees (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl)
          (fun n ↦ (u n).atLower) (fun n ↦ (u n).atUpper)
          Finset.univ (commonClock ∘ extra ∘ final)) := by
  classical
  have hLower := hL
  have hUpper := hU
  obtain ⟨Bl,hMl,hBl,hCl,hLagL,hrL⟩ := hL
  obtain ⟨Bu,hMu,hBu,hCu,hLagU,hrU⟩ := hU
  let _ := hMl
  let _ := hMu
  let _ := hBl
  let _ := hBu
  let _ := hCl
  let _ := hCu
  let jlo : SmoothEmbedding Bl.model I ∞ Bl.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding Bl.embedding
      ⟨hLagL.isImmersion,hLagL.isEmbedding⟩
  let jhi : SmoothEmbedding Bu.model I ∞ Bu.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding Bu.embedding
      ⟨hLagU.isImmersion,hLagU.isEmbedding⟩
  let e : SmoothEmbedding I 𝓘(ℝ,Ambient) ∞ Target Ambient :=
    SmoothEmbedding.ofIsSmoothEmbedding (sphereProductInclusion (Dart E))
      compact_bubble_native_embedding
  have hr₀ : range jlo = L₀ := by
    simpa only [jlo, SmoothEmbedding.coe_ofIsSmoothEmbedding,
      BraneData.support] using hrL
  have hr₁ : range jhi = L₁ := by
    simpa only [jhi, SmoothEmbedding.coe_ofIsSmoothEmbedding,
      BraneData.support] using hrU
  have hLoNonempty : L₀.Nonempty := ⟨(u 0).map (0,0),(u 0).atLower 0⟩
  have hHiNonempty : L₁.Nonempty := ⟨(u 0).map (0,1),(u 0).atUpper 0⟩
  let : Nonempty Target := ⟨hLoNonempty.choose⟩
  let : Nonempty Bl.carrier := range_nonempty_iff_nonempty.mp (hr₀.symm ▸ hLoNonempty)
  let : Nonempty Bu.carrier := range_nonempty_iff_nonempty.mp (hr₁.symm ▸ hHiNonempty)
  have hClosedLo : IsClosed L₀ := by
    rw [← hrL]
    exact (isCompact_range hLagL.isImmersion.contMDiff.continuous).isClosed
  have hClosedHi : IsClosed L₁ := by
    rw [← hrU]
    exact (isCompact_range hLagU.isImmersion.contMDiff.continuous).isClosed
  have hRet : Nonempty (SquareNeighborhoodRetracts Target Ambient L₀ L₁) := by
    rw [← hr₀,← hr₁]
    exact nonempty_squareNeighborhoodRetracts_of_ambientEmbedding e jlo jhi
  obtain ⟨ret⟩ := hRet
  let A := X.chosen
  have hLo : ∀ r,(W.roots r).lower ⊆ L₀ := fun _ ↦ Subset.rfl
  have hHi : ∀ r,(W.roots r).upper ⊆ L₁ := fun _ ↦ Subset.rfl
  have hOriginalLo : ∀ n x,(u n).map (x,0) ∈ L₀ := fun n ↦ (u n).atLower
  have hOriginalHi : ∀ n x,(u n).map (x,1) ∈ L₁ := fun n ↦ (u n).atUpper
  intro extra hExtra
  let State : Finset (Fin A.size) → Prop := fun done ↦
    ∃ η : ℕ → ℕ,StrictMono η ∧
      Nonempty (CoefficientForestCutState A.actual X.trees hLo hHi
        hOriginalLo hOriginalHi done (commonClock ∘ extra ∘ η))
  have hInitial : State ∅ := by
    refine ⟨id,strictMono_id,?_⟩
    exact ⟨CoefficientForestCutState.initial
      (commonClock ∘ extra ∘ id) (hCommon.comp (hExtra.comp strictMono_id))⟩
  have hStep : ∀ (done : Finset (Fin A.size)) (node : Fin A.size),
      (∀ j ∈ done,∀ child,X.trees.forest.IsParent j child → child ∈ done) →
      node ∉ done →
      (∀ child,X.trees.forest.IsParent node child → child ∈ done) →
      State done → State (insert node done) := by
    intro done node _hClosed hNode hReady hState
    obtain ⟨η,hη,⟨S⟩⟩ := hState
    have hJunction : A.ParentExteriorJunctions X.trees.forest
        (commonClock ∘ extra ∘ η) :=
      CompactActualForestPacking.ParentExteriorJunctions.refine A
        (CompactActualForestPacking.ParentExteriorJunctions.refine A hParent extra hExtra)
        η hη
    have hRead := A.ready_state_values_locally_uniform F b
      hLower hUpper hB X.trees hNearest hJunction S node hNode hReady
    obtain ⟨τ,hτ,hNext⟩ := coefficient_state_ready_node_update
      A.actual ret hClosedLo hClosedHi
      jlo.isSmoothEmbedding hr₀.symm jhi.isSmoothEmbedding hr₁.symm
      X.trees X.root_exact hLo hHi hNearest hOriginalLo hOriginalHi
      S node hNode hReady hRead
    refine ⟨η ∘ τ,hη.comp hτ,?_⟩
    exact hNext
  exact X.trees.forest.processed_state_induction State hStep ∅
    (by intro j hj; exact (Finset.notMem_empty j hj).elim) hInitial

end CompactOriginalAllSiteExtraction
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_complete_fixed_pair_cut_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_complete_fixed_pair_cut_state
