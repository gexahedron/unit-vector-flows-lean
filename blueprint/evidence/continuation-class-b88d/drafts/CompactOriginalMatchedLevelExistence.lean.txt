module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleForestLevels
public import JainFirst.Unconditional.ContinuationChordMatching.Compact

/-!
# A matched chain on the same compact filled-level packet

The supplied CompactForestLevelReadback already contains its literal
central and escaping removal witnesses and their completed energy budget.
These fields supply OrderedFilledPunctureLevels directly. The existing
generic matching theorem then uses the compact problem's established
chord-end, escaping and exact-ray inputs on W.ordered itself.

No punctures are removed again, no original energy-budget witness is
reconstructed, and no ordered sequence or filled map is reselected.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer JainFirst.NativeInterface.V2 JainFirst.Analysis StripCompactness
  JainFirst.Unconditional.ContinuationData EquationPassage ContinuationCentralEquationPassage ContinuationRemovable
  ContinuationEndWindowPassage ContinuationChordEnds ContinuationChordMatching

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 400000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- The existing compact matching inputs complete the very same W.
The chord-end and finite-chord hypotheses are properties of the fixed
compact problem, exactly as in compact_exists_matchedLevelChain. There
is no additional removal, limit, matching or neck hypothesis. -/
theorem CompactForestLevelReadback.exists_same_original_matchedLevelChain
    {Pminus Pplus : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
    {L₀ L₁ : Set X}
    {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
    {u : ℕ → ContinuationStrip (F.family.data b)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val}
    {δc δe B χ : ℝ}
    (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLC : LimitLevelsComplete (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁)
      Pminus Pplus L₀ L₁ L₀ L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pminus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pminus Pminus L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pplus Pplus L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pminus L₀ L₁))
    (hFinP : Finite (HamiltonianChord Pplus L₀ L₁))
    (hB : ∀ n,(u n).energy ≤ B) :
    ∃ C : MatchedLevelChain (compactForestSignedEnd Pminus Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
      u W.ordered δc δe B χ W.centralPunctures W.centralLimit, C.Matched := by
  obtain ⟨Bl,hMl,hBl,hCl,hLagl,hrl⟩ := hL
  obtain ⟨Bu,hMu,hBu,hCu,hLagu,hru⟩ := hU
  have := hMl
  have := hMu
  have := hBl
  have := hBu
  have := hCl
  have := hCu
  have hc₀ : IsClosed L₀ := by
    rw [← hrl]
    exact (isCompact_range hLagl.isImmersion.contMDiff.continuous).isClosed
  have hc₁ : IsClosed L₁ := by
    rw [← hru]
    exact (isCompact_range hLagu.isImmersion.contMDiff.continuous).isClosed
  have hFilled : OrderedFilledPunctureLevels (compactForestSignedEnd Pminus Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) univ
      u W.ordered δe B χ W.centralPunctures W.centralLimit :=
    ⟨W.centralFilled,W.centralRemoval,W.sign,W.endPunctures,W.endLimit,
      W.endTest,W.endRadius,W.endFilled,
      fun j ↦ ⟨(W.endPackets j).1,(W.endPackets j).2.1⟩,W.originalBudget⟩
  refine exists_matchedLevelChain (hΩ).isNondegenerate
    (compactForestSignedEnd Pminus Pplus) (fun _ ↦ L₀) (fun _ ↦ L₁)
    (fun _ ↦ univ) hLLC (fun positive ↦ ?_)
    (fun _ ↦ isCompact_univ) (fun positive ↦ ?_)
    (rN := 0) (rP := 1) ?_ ?_ (fun positive ↦ ?_)
    ⟨output,rfl⟩ ⟨input,rfl⟩ u hB W.ordered W.central W.escapingResidual hFilled
  · cases positive
    · exact hLLN
    · exact hLLP
  · obtain ⟨δ,hδ,h⟩ := compact_selected_escaping_limits
      F b hLagl hLagu hc₀ hc₁ hrl hru positive
    refine ⟨δ,hδ,?_⟩
    intro w a ha A hA
    obtain ⟨σ,Z,v,hσ,-,-,hConc,hLimit⟩ := h hδ le_rfl w a ha hA
    exact ⟨σ,Z,v,hσ,hConc,hLimit⟩
  · simpa only [compactForestSignedEnd] using
      compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b false
  · simpa only [compactForestSignedEnd] using
      compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b true
  · cases positive
    · exact hFinN
    · exact hFinP

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.exists_same_original_matchedLevelChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.exists_same_original_matchedLevelChain
