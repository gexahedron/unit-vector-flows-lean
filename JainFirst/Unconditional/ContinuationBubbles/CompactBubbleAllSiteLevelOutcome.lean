module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteExtraction

/-! Literal original native removal outcomes at every site. -/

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
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}

theorem compact_forest_original_level_outcome_at
    {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ) (i : Fin (W.length+1)) :
    NativePunctureRemovalOutcome (W.datum i) (fun _ ↦ L₀) (fun _ ↦ L₁) univ
      (W.punctures i) (W.limit i) (W.filled i) := by
  by_cases hi : i = W.ordered.zeroIndex
  · subst i
    simpa only [CompactForestLevelReadback.datum,CompactForestLevelReadback.punctures,
      CompactForestLevelReadback.limit,CompactForestLevelReadback.filled,↓reduceDIte]
      using W.centralRemoval
  · simpa only [CompactForestLevelReadback.datum,CompactForestLevelReadback.punctures,
      CompactForestLevelReadback.limit,CompactForestLevelReadback.filled,hi,dite_false]
      using (W.endPackets ⟨i,hi⟩).2.1

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_forest_original_level_outcome_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_forest_original_level_outcome_at
