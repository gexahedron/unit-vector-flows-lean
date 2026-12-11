module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConstructedForestConservation
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelExistence
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationTarget
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalParentDomainExteriorJunction

/-! Actual compact forest conservation on the same original level packet.
The intermediate same-W matching adapter keeps its parent certificate
explicit. The two actual wrappers construct the nearest extraction,
obtain the common original parent clock, and construct the finite cuts,
root readouts and class identity internally. The family constants precede
every original sequence and energy bound. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 JainFirst.Analysis StripCompactness
  JainFirst.Unconditional.ContinuationData
  ContinuationCentralEquationPassage ContinuationRemovable
  ContinuationChordEnds ContinuationChordMatching ContinuationBubbles

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

variable {E : Type} [Fintype E]
  {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
  {u : ℕ → ContinuationStrip (F.family.data b)
    (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val}
  {δc δe B χ : ℝ}
  {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}

/-- Match exactly W, then construct the original compact forest cuts and
the resulting fixed-pair class identity on the supplied parent clock.
The matching hypotheses are the established fixed-problem chord-end and
finite-chord interfaces. There is no repeated removal or level selection. -/
theorem compact_matched_forest_conservation_of_parent_junctions
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLC : LimitLevelsComplete (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁)
      Pminus Pplus L₀ L₁ L₀ L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pminus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pminus Pminus L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pplus Pplus L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pminus L₀ L₁))
    (hFinP : Finite (HamiltonianChord Pplus L₀ L₁))
    (hB : ∀ n,(u n).energy ≤ B)
    (X : CompactOriginalAllSiteExtraction W)
    (hNearest : NativeForestNearestRows X.trees.forest)
    {commonClock : ℕ → ℕ} (hCommon : StrictMono commonClock)
    (hParent : X.chosen.ParentExteriorJunctions X.trees.forest commonClock) :
    ∃ C : MatchedLevelChain (compactForestSignedEnd Pminus Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
      u W.ordered δc δe B χ W.centralPunctures W.centralLimit,
      C.Matched ∧
      ∃ τ : ℕ → ℕ,StrictMono τ ∧
        StrictMono (X.chosen.packing.subsequence ∘ (commonClock ∘ τ)) ∧
        ∀ᶠ n in atTop,
          (u (X.chosen.packing.subsequence (commonClock (τ n)))).polygonClass =
            (∑ j : Fin (W.length+1),
              if h : j = W.ordered.zeroIndex then C.central.strip.polygonClass
              else (C.level ⟨j,h⟩).strip.polygonClass) +
            X.trees.fixedPairBubbleClasses (fun _ ↦ rfl) (fun _ ↦ rfl) := by
  obtain ⟨C,hMatch⟩ :=
    CompactForestLevelReadback.exists_same_original_matchedLevelChain
      F b W hL hU hLLC hLLN hLLP hFinN hFinP hB
  obtain ⟨τ,hτ,hOriginal,hClass⟩ :=
    compact_forest_class_conservation_of_parent_junctions
      F b hL hU hLLN hLLP hFinN hFinP hB X hNearest C hMatch hCommon hParent
  exact ⟨C,hMatch,τ,hτ,hOriginal,hClass⟩

/-- The prescribed original compact maximum admits a nearest extraction
and its exact fixed-pair class identity. Parent and root junctions,
matching, completed cuts and whole-level values are all produced
internally, on one further strict original clock. -/
theorem compact_original_forest_class_conservation_on_actual_packing
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLC : LimitLevelsComplete (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁)
      Pminus Pplus L₀ L₁ L₀ L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pminus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pminus Pminus L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pplus Pplus L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pminus L₀ L₁))
    (hFinP : Finite (HamiltonianChord Pplus L₀ L₁))
    (hB : ∀ n,(u n).energy ≤ B)
    (A : CompactActualForestPacking W) :
    ∃ X : CompactOriginalAllSiteExtraction W,
      X.chosen = A ∧ NativeForestNearestRows X.trees.forest ∧
      X.trees.forest.root = X.chosen.payload.root ∧
      HEq X.trees.forest.bubble (fun j ↦ (X.chosen.payload.terminal j).payload) ∧
      X.chosen.packing.subsequence =
        W.ordered.subsequence ∘ X.chosen.τ ∘ X.chosen.retains.select ∧
      ∃ C : MatchedLevelChain (compactForestSignedEnd Pminus Pplus)
        (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
        u W.ordered δc δe B χ W.centralPunctures W.centralLimit,
        C.Matched ∧
        ∃ σ : ℕ → ℕ,StrictMono σ ∧
          StrictMono (X.chosen.packing.subsequence ∘ σ) ∧
          ∀ᶠ n in atTop,
            (u (X.chosen.packing.subsequence (σ n))).polygonClass =
              (∑ j : Fin (W.length+1),
                if h : j = W.ordered.zeroIndex then C.central.strip.polygonClass
                else (C.level ⟨j,h⟩).strip.polygonClass) +
              X.trees.fixedPairBubbleClasses (fun _ ↦ rfl) (fun _ ↦ rfl) := by
  obtain ⟨X,hChosen,hNearest⟩ :=
    exists_compact_original_all_site_extraction_with_nearest_rows
      F b u W A hL hU hB
  obtain ⟨commonClock,hCommon,_hOriginal,hParent⟩ :=
    CompactActualForestPacking.exists_common_parent_domain_exterior_junction_clock
      F b W X.chosen hL hU hB X.trees.forest hNearest
  obtain ⟨C,hMatch,τ,hτ,hOriginal,hClass⟩ :=
    compact_matched_forest_conservation_of_parent_junctions
      F b hL hU hLLC hLLN hLLP hFinN hFinP hB X hNearest hCommon hParent
  exact ⟨X,hChosen,hNearest,X.root_exact,X.payload_exact,X.original_indices,
    C,hMatch,commonClock ∘ τ,hCommon.comp hτ,hOriginal,hClass⟩

/-- The actual selected compact family has its original all-site class
conservation with the existing positive thresholds, chosen before the
sequence and energy bound. Every geometric and cut-state input is
constructed from the original maximum; the remaining arguments are the
established fixed-problem chord-end and finite-chord interfaces. -/
theorem compact_original_forest_class_conservation_for
    (hLLC : LimitLevelsComplete (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁)
      Pminus Pplus L₀ L₁ L₀ L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pminus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pminus Pminus L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pplus Pplus L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pminus L₀ L₁))
    (hFinP : Finite (HamiltonianChord Pplus L₀ L₁))
    (h : CompactSelectedBubbleWindowsFor F b L₀ L₁) :
    CompactOriginalForestClassConservationFor F b L₀ L₁ := by
  obtain ⟨hL,hU,δc,hδc,δe,hδe,χ,hχ,hSeq⟩ := h
  refine ⟨δc,hδc,δe,hδe,χ,hχ,?_⟩
  intro _ _ u B hB
  obtain ⟨W⟩ := exists_compact_forest_level_readback (hSeq u hB)
  obtain ⟨A⟩ := exists_compact_actual_forest_packing F b u W hL hU hB
  obtain ⟨X,_hChosen,hNearest,hRoot,hPayload,hIndices,C,hMatch,σ,hσ,hOriginal,hClass⟩ :=
    compact_original_forest_class_conservation_on_actual_packing
      F b hL hU hLLC hLLN hLLP hFinN hFinP hB A
  exact ⟨W,X,hNearest,hRoot,hPayload,hIndices,C,hMatch,σ,hσ,hOriginal,hClass⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.compact_matched_forest_conservation_of_parent_junctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.compact_matched_forest_conservation_of_parent_junctions

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.compact_original_forest_class_conservation_on_actual_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.compact_original_forest_class_conservation_on_actual_packing

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.compact_original_forest_class_conservation_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.compact_original_forest_class_conservation_for
