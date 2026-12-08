module

public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCore
public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsSource
public import JainFirst.Unconditional.ContinuationRemovable.CompactRemovedLevelsPaper

/-! Genuine concentration windows of the already selected compact
continuation levels. The exact filled maps accompany the same punctures,
profiles, shifts, physical area and original compact brane geometry. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis EquationPassage ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

variable {E : Type} [Fintype E]

local notation "R2" => (ℝ × ℝ)
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- The genuine central and signed windows, with the very same native
unfilled maps, the same filled attachment maps and the same summed
energy. None of these witnesses is reselected from a new limit. -/
def CompactSelectedBubbleWindowsOn
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    {D : ContinuationData Ω} {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (ends : Bool → StripData Ω)
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (S : OrderedCentreRefinement F) (δc δe B χ : ℝ) (Zc : Finset ℂ) (vc : R2 → X) : Prop :=
  ∃ wc : R2 → X,
    NativePunctureRemovalOutcome D (fun _ ↦ L₀) (fun _ ↦ L₁) univ (physicalPunctures Zc) vc wc ∧
    NativeSelectedBubbleWindows u S.subsequence (fun _ ↦ 0) δc univ (physicalPunctures Zc) vc ∧
    ∃ (positive : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Bool)
      (Z : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Finset R2)
      (v : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℂ → X)
      (Q : {i : Fin (N + 1) // i ≠ S.zeroIndex} → Set R2)
      (R : {i : Fin (N + 1) // i ≠ S.zeroIndex} → ℝ)
      (w : {i : Fin (N + 1) // i ≠ S.zeroIndex} → R2 → X),
      (∀ i, NativeEscapingProfile (ends (positive i)) L₀ L₁ univ u S.subsequence (S.centre i)
        (positive i) δe B χ (Z i) (v i) (Q i) (R i) ∧
        NativePunctureRemovalOutcome (ContinuationData.ofStripData (ends (positive i)))
          (fun _ ↦ L₀) (fun _ ↦ L₁) univ (Z i) (realRead (v i)) (w i) ∧
        NativeSelectedBubbleWindows u S.subsequence (S.centre i) δe univ (Z i) (realRead (v i))) ∧
      (∫ q in closedStrip, localContinuationDensity D wc q) +
        (∑ i, ∫ q in closedStrip,
          localContinuationDensity (ContinuationData.ofStripData (ends (positive i))) (w i) q) ≤ B

/-- The compact selected packet uses the literal zero and each actual
signed escaping shift. Every puncture retains its original positive mass
at every radius, and no spurious point is added. -/
theorem compact_selected_bubble_windows_on
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    {D : ContinuationData Ω} {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (ends : Bool → StripData Ω)
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (S : OrderedCentreRefinement F) {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : R2 → X}
    (hδc : 0 < δc) (hδe : 0 < δe)
    (hCentral : OrderedCentralLevelOn u S.subsequence δc B Zc vc)
    (hRemoved : CompactRemovedPuncturePackets ends u S δe B χ Zc vc) :
    CompactSelectedBubbleWindowsOn ends u S δc δe B χ Zc vc := by
  obtain ⟨wc,hC,positive,Z,v,Q,R,w,hEnds,hBound⟩ := hRemoved
  have hK : IsCompact (univ : Set X) := isCompact_univ
  have hConf (n : ℕ) : MapsTo (stripMap (u n).map) closedStrip (univ : Set X) := mapsTo_univ _ _
  have hCentre := ordered_central_bubble_windows (hΩ).isNondegenerate u
    S.strict_subsequence hδc hK hConf hCentral
  refine ⟨wc,hC,hCentre,positive,Z,v,Q,R,w,?_,hBound⟩
  intro i
  exact ⟨(hEnds i).1,(hEnds i).2,
    ordered_escaping_bubble_windows (hΩ).isNondegenerate u hδe hK hConf (hEnds i).1⟩

/-- Same selected ordered compact family and residual control, now with
the native windows for extracting actual bubbles. -/
def CompactSelectedBubbleWindows
    {Pneg Ppos : StripData Ω} {D : ContinuationData Ω}
    {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (δc δe B χ : ℝ) : Prop :=
  let ends := fun positive : Bool ↦ if positive then Ppos else Pneg
  let left := fun _ : Bool ↦ L₀
  let right := fun _ : Bool ↦ L₁
  let target := fun _ : Bool ↦ (univ : Set X)
  ∃ (N : ℕ)
    (F : ContinuationCentreFamily (NativeChargedEscapingProfile ends left right target u δe B χ) N)
    (S : OrderedCentreRefinement F) (Zc : Finset ℂ) (vc : R2 → X),
    (N : ℝ) * χ ≤ B ∧ OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
    (∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (s n))
          atTop (𝓝 0)) ∧
    CompactSelectedBubbleWindowsOn ends u S δc δe B χ Zc vc

/-- No fresh sequence or limit choice is used in the compact adapter. -/
theorem compact_selected_bubble_windows_of_removed
    {Pneg Ppos : StripData Ω} {D : ContinuationData Ω}
    {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {δc δe B χ : ℝ} (hδc : 0 < δc) (hδe : 0 < δe)
    (h : CompactRemovedOrderedLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ) :
    CompactSelectedBubbleWindows (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ := by
  obtain ⟨N,F,S,Zc,vc,hCost,hCent,hResidual,hRem⟩ := h
  exact ⟨N,F,S,Zc,vc,hCost,hCent,hResidual,
    compact_selected_bubble_windows_on _ u S hδc hδe hCent hRem⟩

/-- Actual fixed compact pair with its geometric brane labels, one
original selected member and its full endpoint chord types. -/
def CompactSelectedBubbleWindowsFor
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) (L₀ L₁ : Set X) : Prop :=
  CompactRemovalBraneAt L₀ ∧ CompactRemovalBraneAt L₁ ∧
    ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
      ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
        (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
        {B : ℝ}, (∀ n, (u n).energy ≤ B) →
          CompactSelectedBubbleWindows (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ

/-- Prepare actual compact bubble windows from the checked required
fixed-boundary result, without any assumptions about bubble existence. -/
theorem compact_selected_bubble_windows_for
    {Pneg Ppos : StripData Ω} {F : CompactContinuationFamily (E := E) Pneg Ppos}
    {b : HilbertParameters} {L₀ L₁ : Set X}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (h : CompactRemovedOrderedLevelsFor F b L₀ L₁) :
    CompactSelectedBubbleWindowsFor F b L₀ L₁ := by
  obtain ⟨δc,hδc,δe,hδe,χ,hχ,hSeq⟩ := h
  refine ⟨hL,hU,δc,hδc,δe,hδe,χ,hχ,?_⟩
  intro _ _ u _ hB
  exact compact_selected_bubble_windows_of_removed u hδc hδe (hSeq u hB)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_bubble_windows_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_bubble_windows_on

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_bubble_windows_of_removed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_bubble_windows_of_removed

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_bubble_windows_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_bubble_windows_for
