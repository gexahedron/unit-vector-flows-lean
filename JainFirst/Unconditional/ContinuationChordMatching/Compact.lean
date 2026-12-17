module

public import JainFirst.Unconditional.ContinuationChordMatching.Chain
public import JainFirst.Unconditional.ContinuationRemovable.CompactRemovedLevelsPaper
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCompactPaperEndpoints

/-!
# Matched chains of the compact selected continuation problems

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

The compact selected problems are the members `F.family.data b` of a `CompactContinuationFamily Pneg Ppos` on
the sphere product, with one fixed lower label `L₀` and one fixed upper label `L₁` (eight of the nine
`PaperContinuation` constructors). The ordered-levels output for such a member is the body of
`CompactOrderedContinuationLevels` (OrderedSelectedCompact.lean).

* `compact_exists_matchedLevelChain`: for EVERY witness `(N, Fam, S, Zc, vc)` of that body (its central clause,
  vanishing escaping-window clause and energy budget), the matched chain of completed levels exists for those
  very objects. The removal (`continuation-maps--central-removable-singularities`) is applied to the same
  witnesses (`ordered_native_puncture_removal_packets`, `compact_removed_puncture_packets`).
* `CompactMatchedOrderedLevels` / `compactMatchedOrderedLevels_of_ordered`: the published existential with the
  matched chain added inside it, for the same witnesses (no reselection).
* `CompactMatchedOrderedLevelsFor` / `compactMatchedOrderedLevelsFor_of_ordered`: the same for the producers'
  family statement `CompactOrderedContinuationLevelsFor`, with the same thresholds.

The remaining hypotheses are properties of the fixed problem: the two label branes (`CompactRemovalBraneAt`,
compact Lagrangian, as used by the removal action and by the producers' escaping-limit theorem
`compact_selected_escaping_limits`), the chord-end statements of the member and of the two
autonomous end data, and finiteness of the complete chords of the two end data.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.StripCompactness JainFirst.Analysis
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationRemovable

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

/-- **Compact selected problems: the matched chain of every ordered-levels witness.** For the member
`F.family.data b`, every bounded-energy sequence `u` between complete chords and every witness `S`, `Zc`, `vc`
of the ordered-levels output (`hCentral`, `hres`, `hBudget`), the completed levels of exactly these objects
form a matched chain between the original outer chords. -/
theorem compact_exists_matchedLevelChain {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters) {L₀ L₁ : Set X}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLC : LimitLevelsComplete (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg Ppos L₀ L₁ L₀ L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg
      Pneg L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Ppos) (fun _ ↦ L₀) (fun _ ↦ L₁) Ppos
      Ppos L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pneg L₀ L₁)) (hFinP : Finite (HamiltonianChord Ppos L₀ L₁))
    {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δc δe B χ : ℝ} (hB : ∀ n, (u n).energy ≤ B) {N : ℕ}
    {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile
      (fun positive : Bool ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ (univ : Set X)) u δe B χ) N}
    (S : OrderedCentreRefinement Fam) {Zc : Finset ℂ} {vc : R2 → X}
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hres : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
      (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
      Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0))
    (hBudget : OrderedNativeLevelEnergyBudget (fun positive : Bool ↦ if positive then Ppos else Pneg)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) u S δe B χ vc) :
    ∃ C : MatchedLevelChain (fun positive : Bool ↦ if positive then Ppos else Pneg)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) u S δc δe B χ Zc vc, C.Matched := by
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
  have hPackets := ordered_native_puncture_removal_packets
    (fun positive : Bool ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)
    (fun _ ↦ (univ : Set X)) u S isCompact_univ (fun _ ↦ isCompact_univ)
    (fun _ ↦ mapsTo_univ _ _) hCentral hBudget
  have hFilled : OrderedFilledPunctureLevels (fun positive : Bool ↦ if positive then Ppos else Pneg)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) univ u S δe B χ Zc vc :=
    compact_removed_puncture_packets (fun positive : Bool ↦ if positive then Ppos else Pneg) u S
      hLagl hLagu hrl hru hc₀ hc₁ hPackets
  refine exists_matchedLevelChain (hΩ).isNondegenerate
    (fun positive : Bool ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)
    (fun _ ↦ (univ : Set X)) hLLC (fun positive ↦ ?_)
    (fun _ ↦ isCompact_univ) (fun positive ↦ ?_) (rN := 0) (rP := 1) ?_ ?_ (fun positive ↦ ?_)
    ⟨output, rfl⟩ ⟨input, rfl⟩ u hB S hCentral hres hFilled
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

/-- **The ordered-levels output of a compact selected sequence, matched.** The body of
`CompactOrderedContinuationLevels` with, for the same witnesses, a matched chain of completed levels. -/
def CompactMatchedOrderedLevels {Pneg Ppos : StripData Ω} {D : ContinuationData Ω}
    {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (δc δe B χ : ℝ) : Prop :=
  ∃ (N : ℕ) (Fam : ContinuationCentreFamily (NativeChargedEscapingProfile
      (fun positive : Bool ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ (univ : Set X)) u δe B χ) N)
    (S : OrderedCentreRefinement Fam) (Zc : Finset ℂ) (vc : R2 → X),
    (N : ℝ) * χ ≤ B ∧ OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
    (∀ i, i ≠ S.zeroIndex → NativeChargedEscapingProfile
      (fun positive : Bool ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ (univ : Set X)) u δe B χ S.subsequence (S.centre i)) ∧
    (∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (s n))
          atTop (𝓝 0)) ∧
    OrderedNativeLevelEnergyBudget (fun positive : Bool ↦ if positive then Ppos else Pneg)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) u S δe B χ vc ∧
    ∃ C : MatchedLevelChain (fun positive : Bool ↦ if positive then Ppos else Pneg)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) u S δc δe B χ Zc vc, C.Matched

/-- **The same witnesses, matched.** Every witness of the published ordered-levels output of a compact
selected sequence carries the matched chain of its completed levels. -/
theorem compactMatchedOrderedLevels_of_ordered {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters) {L₀ L₁ : Set X}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLC : LimitLevelsComplete (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg Ppos L₀ L₁ L₀ L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg
      Pneg L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Ppos) (fun _ ↦ L₀) (fun _ ↦ L₁) Ppos
      Ppos L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pneg L₀ L₁)) (hFinP : Finite (HamiltonianChord Ppos L₀ L₁))
    {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δc δe B χ : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    (h : CompactOrderedContinuationLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ) :
    CompactMatchedOrderedLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ := by
  obtain ⟨N, Fam, S, Zc, vc, hCost, hCentral, hProf, hres, hBudget⟩ := h
  exact ⟨N, Fam, S, Zc, vc, hCost, hCentral, hProf, hres, hBudget,
    compact_exists_matchedLevelChain F b hL hU hLLC hLLN hLLP hFinN hFinP u hB S hCentral hres
      hBudget⟩

/-- The matched form of the producers' family statement `CompactOrderedContinuationLevelsFor`. -/
def CompactMatchedOrderedLevelsFor {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters) (L₀ L₁ : Set X) :
    Prop :=
  ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
    ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
      (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) →
        CompactMatchedOrderedLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ

/-- **The producers' family statement, matched with the same thresholds and witnesses.** -/
theorem compactMatchedOrderedLevelsFor_of_ordered {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters) {L₀ L₁ : Set X}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLC : LimitLevelsComplete (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg Ppos L₀ L₁ L₀ L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg
      Pneg L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Ppos) (fun _ ↦ L₀) (fun _ ↦ L₁) Ppos
      Ppos L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pneg L₀ L₁)) (hFinP : Finite (HamiltonianChord Ppos L₀ L₁))
    (h : CompactOrderedContinuationLevelsFor F b L₀ L₁) :
    CompactMatchedOrderedLevelsFor F b L₀ L₁ := by
  obtain ⟨δc, hδc, δe, hδe, χ, hχ, hGiven⟩ := h
  refine ⟨δc, hδc, δe, hδe, χ, hχ, ?_⟩
  intro input output u B hB
  exact compactMatchedOrderedLevels_of_ordered F b hL hU hLLC hLLN hLLP hFinN hFinP u hB
    (hGiven u hB)

/-- **The matching statement for one compact member**: every bounded-energy sequence between complete chords
and every witness of its ordered-levels output carry a matched chain of completed levels. -/
def CompactLevelsMatch {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) (L₀ L₁ : Set X) : Prop :=
  ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δc δe B χ : ℝ}, (∀ n, (u n).energy ≤ B) →
    ∀ {N : ℕ} {Fam : ContinuationCentreFamily (NativeChargedEscapingProfile
        (fun positive : Bool ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁)
        (fun _ ↦ (univ : Set X)) u δe B χ) N}
      (S : OrderedCentreRefinement Fam) {Zc : Finset ℂ} {vc : R2 → X},
      OrderedCentralLevelOn u S.subsequence δc B Zc vc →
      (∀ W : Set R2, IsCompact W → W ⊆ closedStrip → ∀ a : ℕ → ℝ,
        (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0)) →
      OrderedNativeLevelEnergyBudget (fun positive : Bool ↦ if positive then Ppos else Pneg)
        (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) u S δe B χ vc →
      ∃ C : MatchedLevelChain (fun positive : Bool ↦ if positive then Ppos else Pneg)
        (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ (univ : Set X)) u S δc δe B χ Zc vc, C.Matched

/-- `CompactLevelsMatch` from the problem's branes, chord-end statements and chord finiteness. -/
theorem compactLevelsMatch {Pneg Ppos : StripData Ω}
    (F : CompactContinuationFamily (E := E) Pneg Ppos) (b : HilbertParameters) {L₀ L₁ : Set X}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLC : LimitLevelsComplete (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg Ppos L₀ L₁ L₀ L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁) Pneg
      Pneg L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Ppos) (fun _ ↦ L₀) (fun _ ↦ L₁) Ppos
      Ppos L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pneg L₀ L₁)) (hFinP : Finite (HamiltonianChord Ppos L₀ L₁)) :
    CompactLevelsMatch F b L₀ L₁ := by
  intro input output u δc δe B χ hB N Fam S Zc vc hCentral hres hBudget
  exact compact_exists_matchedLevelChain F b hL hU hLLC hLLN hLLP hFinN hFinP u hB S hCentral hres
    hBudget

end Compact

end JainFirst.Unconditional.ContinuationChordMatching
