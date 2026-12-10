module

public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.Main
public import JainFirst.Unconditional.ContinuationChordMatching.Compact

/-!
# Unbroken convergence for the original compact continuation members

The supplied matched central level belongs to the given zero-centre
refinement and has no concentration points.  This file discharges the
escaping-window, chord-finiteness and exact-ray inputs of the generic
full-square theorem for the actual compact continuation family.
No refinement, central map, member, or endpoint path is selected again.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationUnbrokenConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.StripCompactness JainFirst.Analysis
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)

section Compact

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- Whole-square convergence to the literal supplied central map in a
compact continuation problem, with the original full outer chords. -/
theorem compact_converges_of_matched_central_only {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters) {L₀ L₁ : Set X}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pneg)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg Pneg L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Ppos)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Ppos Ppos L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pneg L₀ L₁))
    (hFinP : Finite (HamiltonianChord Ppos L₀ L₁))
    {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δc δe B χ : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile
      (fun positive : Bool ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ (univ : Set X)) u δe B χ) 0}
    (S : OrderedCentreRefinement Fam) {vc : R2 → X}
    (C : MatchedLevelChain (fun positive : Bool ↦ if positive then Ppos else Pneg)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) u S δc δe B χ ∅ vc)
    (hC : C.Matched)
    (hres : ∀ V' : Set R2, IsCompact V' → V' ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u V' (S.subsequence n) (a n)) atTop (𝓝 0)) :
    ∃ w : ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val,
      w.map = C.central.strip.map ∧
      (∀ z ∈ closedStrip, stripMap w.map z = vc z) ∧
      Tendsto (fun n ↦ (u (S.subsequence n)).map) atTop (𝓝 w.map) := by
  obtain ⟨Bl, hMl, hBl, hCl, hLagl, hrl⟩ := hL
  obtain ⟨Bu, hMu, hBu, hCu, hLagu, hru⟩ := hU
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
  refine converges_of_matched_central_only (hΩ).isNondegenerate
    (fun positive : Bool ↦ if positive then Ppos else Pneg)
    (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X))
    (fun positive ↦ ?_) (fun _ ↦ isCompact_univ) (fun positive ↦ ?_)
    (rN := 0) (rP := 1) ?_ ?_ (fun positive ↦ ?_) u hB S C hC hres
  · cases positive
    · exact hLLN
    · exact hLLP
  · obtain ⟨δ, hδ, h⟩ := compact_selected_escaping_limits F b hLagl hLagu hc₀ hc₁ hrl hru positive
    refine ⟨δ, hδ, ?_⟩
    intro w a ha A hA
    obtain ⟨σ, Z, v, hσ, -, -, hconc, hlim⟩ := h hδ le_rfl w a ha hA
    exact ⟨σ, Z, v, hσ, hconc, hlim⟩
  · simpa using compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b false
  · simpa using compact_selected_exact_endpoint_ray (L₀ := L₀) (L₁ := L₁) F b true
  · cases positive
    · exact hFinN
    · exact hFinP

/-- The topological unbroken statement for every supplied central-only
matched extraction of one original compact continuation member. -/
def CompactUnbrokenConverges {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters)
    (L₀ L₁ : Set X) : Prop :=
  ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δc δe B χ : ℝ}, (∀ n, (u n).energy ≤ B) →
    ∀ {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile
        (fun positive : Bool ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)
        (fun _ ↦ (univ : Set X)) u δe B χ) 0}
      (S : OrderedCentreRefinement Fam) {vc : R2 → X}
      (C : MatchedLevelChain (fun positive : Bool ↦ if positive then Ppos else Pneg)
        (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) u S δc δe B χ ∅ vc),
      C.Matched →
      (∀ V' : Set R2, IsCompact V' → V' ⊆ closedStrip → ∀ a : ℕ → ℝ,
        (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u V' (S.subsequence n) (a n))
          atTop (𝓝 0)) →
      ∃ w : ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val,
        w.map = C.central.strip.map ∧
        (∀ z ∈ closedStrip, stripMap w.map z = vc z) ∧
        Tendsto (fun n ↦ (u (S.subsequence n)).map) atTop (𝓝 w.map)

/-- The compact problem's existing geometric data discharge every
analytic input of its topological unbroken statement. -/
theorem compactUnbrokenConverges {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters) {L₀ L₁ : Set X}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pneg)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg Pneg L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Ppos)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Ppos Ppos L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pneg L₀ L₁))
    (hFinP : Finite (HamiltonianChord Ppos L₀ L₁)) :
    CompactUnbrokenConverges F b L₀ L₁ := by
  intro input output u δc δe B χ hB Fam S vc C hC hres
  exact compact_converges_of_matched_central_only F b hL hU hLLN hLLP hFinN hFinP
    u hB S C hC hres

end Compact

end JainFirst.Unconditional.ContinuationUnbrokenConvergence
