module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteRootMarks
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteEdgeMarks
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention

/-! Retain the actual nearest-parent rows when assembling compact bubble trees.
The supplied original maximum, all root labels, payloads and original sequence
are retained in one extraction. The family result chooses its three positive
constants before the sequence and its energy bound. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "Ω" => sphereProductForm (Dart E)

variable {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {δc δe B χ : ℝ}

/-- Construct the nearest rows from the actual compact maximum and its proved
original root/edge comparisons. This does not assert nearest rows for an
arbitrary previously chosen weak forest. -/
theorem exists_compact_original_all_site_extraction_with_nearest_rows
    {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
    (A : CompactActualForestPacking W)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n, (u n).energy ≤ B) :
    ∃ X : CompactOriginalAllSiteExtraction W,
      X.chosen = A ∧ NativeForestNearestRows X.trees.forest := by
  have hOrder (i j : Fin (W.length+1)) (hij : i < j) :
      Tendsto (fun n ↦ W.ordered.centre j (A.τ n)-W.ordered.centre i (A.τ n)) atTop atTop :=
    (W.ordered.divergence i j hij).comp A.strict.tendsto_atTop
  obtain ⟨Forest,hForest,hPayload,hNearest⟩ :=
    exists_matched_forest_with_nearest_rows_of_anchored_native_marks
      A.payload A.retains A.actual.shapes.anchors hOrder W.site_injective
      (fun i ↦ W.filled i.1 i.2.val)
      (compact_actual_forest_root_marks_equal F b u W A hL hU hB)
      (fun i j z hNear _ hAt ↦
        compact_actual_forest_edge_marks_equal F b u W A hL hU hB i j z hNear hAt)
  have hSeed : Surjective (FrozenPayloadPackingTrimmed.ofFull A.seedPayload).root := by
    change Surjective A.seedPayload.root
    rw [A.seedRoot]
    exact A.seedSites.surjective
  obtain ⟨T,hT,_⟩ := exists_original_rescaled_matched_bubble_trees
    A.payload A.retains A.actual hSeed (fun i ↦ W.filled i.1 i.2.val)
      (F := Forest) hForest
  have hRows : NativeForestNearestRows T.forest := by
    rw [hT]
    exact hNearest
  refine ⟨⟨A,T,?_,?_,A.sequence_exact⟩,rfl,hRows⟩
  · rw [hT,hForest]
  · rw [hT]
    exact hPayload

/-- The actual compact selected-window input supplies all original trees and
their nearest rows with uniform family constants. The single returned
extraction carries exact original maps, labels, payloads and sequence. -/
theorem compact_original_all_site_extraction_with_nearest_rows_for
    {Pminus Pplus : StripData Ω}
    {F : CompactContinuationFamily (E := E) Pminus Pplus} {b : HilbertParameters}
    (h : CompactSelectedBubbleWindowsFor F b L₀ L₁) :
    ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
      ∀ {i : HamiltonianChord Pplus L₀ L₁} {o : HamiltonianChord Pminus L₀ L₁}
        (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val)
        {B : ℝ}, (∀ n, (u n).energy ≤ B) →
        ∃ W : CompactForestLevelReadback Pminus Pplus u δc δe B χ,
          ∃ X : CompactOriginalAllSiteExtraction W, NativeForestNearestRows X.trees.forest := by
  obtain ⟨hL,hU,δc,hδc,δe,hδe,χ,hχ,hSeq⟩ := h
  refine ⟨δc,hδc,δe,hδe,χ,hχ,?_⟩
  intro _ _ u B hB
  obtain ⟨W⟩ := exists_compact_forest_level_readback (hSeq u hB)
  obtain ⟨A⟩ := exists_compact_actual_forest_packing F b u W hL hU hB
  obtain ⟨X,_,hNearest⟩ :=
    exists_compact_original_all_site_extraction_with_nearest_rows F b u W A hL hU hB
  exact ⟨W,X,hNearest⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_original_all_site_extraction_with_nearest_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_original_all_site_extraction_with_nearest_rows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_all_site_extraction_with_nearest_rows_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_all_site_extraction_with_nearest_rows_for
