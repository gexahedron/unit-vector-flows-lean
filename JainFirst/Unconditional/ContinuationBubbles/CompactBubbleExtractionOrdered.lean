module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionCommon
public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindowsPaper

/-! The required compact ordinary, retained-image, and mixed fixed
comparisons carry the same finite central and signed concentration sets.
Every genuine point has its raw rescaled graph and a physical bubble
on one common original subsequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationCentralEquationPassage EquationPassage ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- Exact simultaneous proof packet for the compact selected native
levels: same finite punctures, same filled maps, same signs and original
energy budget, on the actual ordered further refinement. -/
def CompactOrderedNativeBubbles
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (δc δe B χ : ℝ) : Prop :=
  let D := F.family.data b
  let ends (positive : Bool) := if positive then Ppos else Pneg
  let left := fun _ : Bool ↦ L₀
  let right := fun _ : Bool ↦ L₁
  let target := fun _ : Bool ↦ (univ : Set X)
  ∃ (N : ℕ)
    (f : ContinuationCentreFamily (NativeChargedEscapingProfile ends left right target u δe B χ) N)
    (S : OrderedCentreRefinement f) (Zc : Finset ℂ) (vc wc : R2 → X),
    (N : ℝ) * χ ≤ B ∧
    NativePunctureRemovalOutcome D (fun _ ↦ L₀) (fun _ ↦ L₁) univ (physicalPunctures Zc) vc wc ∧
    NativeSelectedBubbleWindows u S.subsequence (fun _ ↦ 0) δc univ (physicalPunctures Zc) vc ∧
    (∀ p ∈ physicalPunctures Zc,
      CompactNativeBubbleAlong D L₀ L₁
        (compactSelectedPhysicalGraph u S.subsequence (fun _ ↦ 0)) p B) ∧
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
        NativeSelectedBubbleWindows u S.subsequence (S.centre i) δe univ (Z i) (realRead (v i)) ∧
        ∀ p ∈ Z i, CompactNativeBubbleAlong (ContinuationData.ofStripData (ends (positive i))) L₀ L₁
          (compactSelectedPhysicalGraph u S.subsequence (S.centre i)) p B) ∧
      (∫ q in closedStrip, localContinuationDensity D wc q) +
        (∑ i, ∫ q in closedStrip,
          localContinuationDensity (ContinuationData.ofStripData (ends (positive i))) (w i) q) ≤ B

/-- Consumes the exact already selected windows, punctures and filled
levels. No new limits or branes are substituted; the two end signs are
originally distinct and each is read in its exact collar. -/
theorem compact_ordered_native_bubbles_of_windows
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {δc δe B χ : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    (h : CompactSelectedBubbleWindows (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ) :
    CompactOrderedNativeBubbles F b u δc δe B χ := by
  classical
  obtain ⟨N,f,S,Zc,vc,hCount,_,_,wc,hc,hWin,positive,Z,v,Q,R,w,hEnds,hBudget⟩ := h
  let T := {i : Fin (N + 1) // i ≠ S.zeroIndex}
  let I' := Unit ⊕ T
  let a : I' → ℕ → ℝ := Sum.elim (fun _ _ ↦ 0) (fun i ↦ S.centre i)
  let δ : I' → ℝ := Sum.elim (fun _ ↦ δc) (fun _ ↦ δe)
  let Z' : I' → Finset R2 := Sum.elim (fun _ ↦ physicalPunctures Zc) Z
  let v' : I' → R2 → X := Sum.elim (fun _ ↦ vc) (fun i ↦ realRead (v i))
  let d : I' → ContinuationData Ω := Sum.elim (fun _ ↦ F.family.data b)
    (fun i ↦ ContinuationData.ofStripData (if positive i then Ppos else Pneg))
  have hWin' : ∀ i, NativeSelectedBubbleWindows u S.subsequence (a i) (δ i) univ (Z' i) (v' i) := by
    intro i
    cases i with
    | inl _ => exact hWin
    | inr i => exact (hEnds i).2.2
  have hData : ∀ i p, p ∈ Z' i → CompactBubbleLocalDatum u S.subsequence (a i) (d i) p := by
    intro i p _
    cases i with
    | inl _ => exact compact_bubble_zero_shift_local u S.subsequence p
    | inr i =>
      exact compact_bubble_signed_local F b u S.subsequence (S.centre i) (positive i)
        (hEnds i).1.escape p
  obtain ⟨τ,hτ,_,hRef,hBub⟩ := compact_native_bubbles_on_common_refinement F b u hL hU S.subsequence
    S.strict_subsequence a δ Z' v' hWin' d hData (fun _ _ ↦ univ) (fun _ _ ↦ B) (by
      intro i p _
      exact ⟨MeasurableSet.univ,univ_mem,Eventually.of_forall fun n ↦
        ((selected_shifted_bubble_density_control u S.subsequence (a i) n).2.2 univ).trans
          (hB (S.subsequence n))⟩)
  let S' := S.further τ hτ
  refine ⟨N,f,S',Zc,vc,wc,hCount,hc,hRef (Sum.inl ()),hBub (Sum.inl ()),
    positive,Z,v,Q,R,w,?_,hBudget⟩
  intro i
  exact ⟨(hEnds i).1.refine hτ,(hEnds i).2.1,hRef (Sum.inr i),hBub (Sum.inr i)⟩

/-- Required fixed compact comparison, including full typed endpoints
and the one positive cap chosen for each actual paper comparison. -/
def CompactNativeBubblesFor
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) (L₀ L₁ : Set X) : Prop :=
  ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
    ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
      (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) → CompactOrderedNativeBubbles F b u δc δe B χ

theorem compact_native_bubbles_for
    {Pneg Ppos : StripData Ω} {F : CompactContinuationFamily (E := E) Pneg Ppos}
    {b : HilbertParameters} (h : CompactSelectedBubbleWindowsFor F b L₀ L₁) :
    CompactNativeBubblesFor F b L₀ L₁ := by
  obtain ⟨hL,hU,δc,hδc,δe,hδe,χ,hχ,hSeq⟩ := h
  refine ⟨δc,hδc,δe,hδe,χ,hχ,?_⟩
  intro _ _ u B hB
  exact compact_ordered_native_bubbles_of_windows F b u hL hU hB (hSeq u hB)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_ordered_native_bubbles_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_ordered_native_bubbles_of_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_native_bubbles_for' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_native_bubbles_for
