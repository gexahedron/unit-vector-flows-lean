module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFiniteForestExcision
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAllRootExteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassSewing

/-! Compact class conservation from the constructed original forest state.
The common original parent certificate is the only remaining geometric
input. Actual root producers choose their clock after it; finite cuts
then construct the state on a further original clock. Whole filled-level
convergence, neck control and final class sewing are proved by the
existing adapters. No state or class identity is supplied as a premise. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional

open Floer Floer.V4 JainFirst.Analysis StripCompactness
  ContinuationData ContinuationCentralEquationPassage ContinuationRemovable
  ContinuationChordEnds ContinuationChordMatching ContinuationBubbles ContinuationLevelClass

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

namespace ContinuationBubbles.CompactOriginalAllSiteExtraction

/-- The actual root selection may be inserted after the original parent
clock. Finite postorder cuts then produce a completed state on that same
refined clock, together with the retained all-root exterior certificate. -/
theorem exists_completed_state_with_root_junctions
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    (X : CompactOriginalAllSiteExtraction W)
    (hNearest : NativeForestNearestRows X.trees.forest)
    {commonClock : ℕ → ℕ} (hCommon : StrictMono commonClock)
    (hParent : X.chosen.ParentExteriorJunctions X.trees.forest commonClock) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧
      X.RootExteriorJunctions (commonClock ∘ τ) ∧
      Nonempty (CoefficientForestCutState (lo := L₀) (hi := L₁)
        X.chosen.actual X.trees (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl)
        (fun n ↦ (u n).atLower) (fun n ↦ (u n).atUpper)
        Finset.univ (commonClock ∘ τ)) := by
  obtain ⟨extra,hExtra,_hOriginal,hRoot⟩ :=
    exists_root_exterior_junctions_after F b W hL hU hB X hNearest commonClock hCommon
  obtain ⟨final,hFinal,hState⟩ :=
    exists_complete_fixed_pair_cut_state F b hL hU hB X hNearest
      hCommon hParent extra hExtra
  exact ⟨extra ∘ final,hExtra.comp hFinal,
    RootExteriorJunctions.refine X hRoot final hFinal,hState⟩

end ContinuationBubbles.CompactOriginalAllSiteExtraction

namespace ContinuationLevelClass

/-- The same original compact forest satisfies the literal fixed-pair
class identity once its original parent-junction certificate is supplied.
All states, whole filled-level limits, root junctions and neck estimates
are constructed internally. The remaining certificate is produced by the
separate actual common-parent geometry, never by a modified-map equation. -/
theorem compact_forest_class_conservation_of_parent_junctions
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pminus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pminus Pminus L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pplus Pplus L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pminus L₀ L₁))
    (hFinP : Finite (HamiltonianChord Pplus L₀ L₁))
    (hB : ∀ n,(u n).energy ≤ B)
    (X : CompactOriginalAllSiteExtraction W)
    (hNearest : NativeForestNearestRows X.trees.forest)
    (C : MatchedLevelChain (compactForestSignedEnd Pminus Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
      u W.ordered δc δe B χ W.centralPunctures W.centralLimit)
    (hMatch : C.Matched)
    {commonClock : ℕ → ℕ} (hCommon : StrictMono commonClock)
    (hParent : X.chosen.ParentExteriorJunctions X.trees.forest commonClock) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧
      StrictMono (X.chosen.packing.subsequence ∘ (commonClock ∘ τ)) ∧
      ∀ᶠ n in atTop,
        (u (X.chosen.packing.subsequence (commonClock (τ n)))).polygonClass =
          (∑ j : Fin (W.length+1),
            if h : j = W.ordered.zeroIndex then C.central.strip.polygonClass
            else (C.level ⟨j,h⟩).strip.polygonClass) +
          X.trees.fixedPairBubbleClasses (fun _ ↦ rfl) (fun _ ↦ rfl) := by
  obtain ⟨extra,hExtra,hRoot,⟨S⟩⟩ :=
    CompactOriginalAllSiteExtraction.exists_completed_state_with_root_junctions
      F b hL hU hB X hNearest hCommon hParent
  obtain ⟨final,hFinal,hClass⟩ :=
    compact_complete_state_fixed_pair_class_conservation
      F b hL hU hLLN hLLP hFinN hFinP hB X C hMatch hRoot S
  refine ⟨extra ∘ final,hExtra.comp hFinal,
    X.chosen.packing.strict.comp (hCommon.comp (hExtra.comp hFinal)),?_⟩
  exact hClass

end ContinuationLevelClass
end JainFirst.Unconditional

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_completed_state_with_root_junctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_completed_state_with_root_junctions

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.compact_forest_class_conservation_of_parent_junctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.compact_forest_class_conservation_of_parent_junctions
