module

public import JainFirst.Unconditional.ContinuationBubbles.CompactSelectedWindows

/-! Literal level readback on a selected compact continuation sequence. -/

@[expose] public noncomputable section

open BigOperators Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  EquationPassage ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option pp.sorrySource true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}

def compactForestSignedEnd (Pneg Ppos : StripData Ω) (positive : Bool) : StripData Ω :=
  if positive then Ppos else Pneg

/-- Literal readback of all selected compact level data. The central
map and both signed outer maps retain the actual filled values used
by the removable-puncture proof. -/
structure CompactForestLevelReadback
    (Pneg Ppos : StripData Ω)
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (δc δe B χ : ℝ) where
  length : ℕ
  raw : ContinuationCentreFamily (NativeChargedEscapingProfile (compactForestSignedEnd Pneg Ppos)
    (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) u δe B χ) length
  ordered : OrderedCentreRefinement raw
  centralPunctures : Finset ℂ
  centralLimit : R2 → X
  centralFilled : R2 → X
  count : (length : ℝ) * χ ≤ B
  central : OrderedCentralLevelOn u ordered.subsequence δc B centralPunctures centralLimit
  centralRemoval : NativePunctureRemovalOutcome D (fun _ ↦ L₀) (fun _ ↦ L₁) univ
    (physicalPunctures centralPunctures) centralLimit centralFilled
  centralWindows : NativeSelectedBubbleWindows u ordered.subsequence (fun _ ↦ 0)
    δc univ (physicalPunctures centralPunctures) centralLimit
  sign : {i : Fin (length+1) // i ≠ ordered.zeroIndex} → Bool
  endPunctures : {i : Fin (length+1) // i ≠ ordered.zeroIndex} → Finset R2
  endLimit : {i : Fin (length+1) // i ≠ ordered.zeroIndex} → ℂ → X
  endTest : {i : Fin (length+1) // i ≠ ordered.zeroIndex} → Set R2
  endRadius : {i : Fin (length+1) // i ≠ ordered.zeroIndex} → ℝ
  endFilled : {i : Fin (length+1) // i ≠ ordered.zeroIndex} → R2 → X
  endPackets : ∀ i, NativeEscapingProfile (compactForestSignedEnd Pneg Ppos (sign i))
    L₀ L₁ univ u ordered.subsequence (ordered.centre i) (sign i) δe B χ
      (endPunctures i) (endLimit i) (endTest i) (endRadius i) ∧
    NativePunctureRemovalOutcome (ContinuationData.ofStripData (compactForestSignedEnd Pneg Ppos (sign i)))
      (fun _ ↦ L₀) (fun _ ↦ L₁) univ (endPunctures i) (realRead (endLimit i)) (endFilled i) ∧
    NativeSelectedBubbleWindows u ordered.subsequence (ordered.centre i)
      δe univ (endPunctures i) (realRead (endLimit i))
  originalBudget : (∫ q in closedStrip, localContinuationDensity D centralFilled q) +
      (∑ i, ∫ q in closedStrip, localContinuationDensity
        (ContinuationData.ofStripData (compactForestSignedEnd Pneg Ppos (sign i))) (endFilled i) q) ≤ B
  escapingResidual : ∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - ordered.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (ordered.subsequence n) (s n))
          atTop (𝓝 0)

variable {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}

/-- Preserve the witnesses from one chosen window packet. -/
theorem exists_compact_forest_level_readback
    {Pminus Pplus : StripData Ω}
    (h : CompactSelectedBubbleWindows (Pneg := Pminus) (Ppos := Pplus) u δc δe B χ) :
    Nonempty (CompactForestLevelReadback (E := E) (D := D) (L₀ := L₀) (L₁ := L₁) (input := input) (output := output) Pminus Pplus u δc δe B χ) := by
  obtain ⟨N,f,S,Zc,vc,hCount,hCentral,hResidual,hWin⟩ := h
  obtain ⟨wc,hRem,hWindows,sgn,Z,v,Q,R,w,hEnd,hB⟩ := hWin
  exact ⟨⟨N,f,S,Zc,vc,wc,hCount,hCentral,hRem,hWindows,sgn,Z,v,Q,R,w,hEnd,hB,hResidual⟩⟩

def CompactForestLevelReadback.punctures {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback (E := E) (D := D) (L₀ := L₀) (L₁ := L₁) (input := input) (output := output) Pminus Pplus u δc δe B χ) (i : Fin (W.length+1)) : Finset R2 :=
  if hi : i = W.ordered.zeroIndex then physicalPunctures W.centralPunctures
  else W.endPunctures ⟨i,hi⟩

def CompactForestLevelReadback.datum {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback (E := E) (D := D) (L₀ := L₀) (L₁ := L₁) (input := input) (output := output) Pminus Pplus u δc δe B χ) (i : Fin (W.length+1)) : ContinuationData Ω :=
  if hi : i = W.ordered.zeroIndex then D
  else ContinuationData.ofStripData (compactForestSignedEnd Pminus Pplus (W.sign ⟨i,hi⟩))

def CompactForestLevelReadback.limit {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback (E := E) (D := D) (L₀ := L₀) (L₁ := L₁) (input := input) (output := output) Pminus Pplus u δc δe B χ) (i : Fin (W.length+1)) : R2 → X :=
  if hi : i = W.ordered.zeroIndex then W.centralLimit else realRead (W.endLimit ⟨i,hi⟩)

def CompactForestLevelReadback.filled {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback (E := E) (D := D) (L₀ := L₀) (L₁ := L₁) (input := input) (output := output) Pminus Pplus u δc δe B χ) (i : Fin (W.length+1)) : R2 → X :=
  if hi : i = W.ordered.zeroIndex then W.centralFilled else W.endFilled ⟨i,hi⟩

def CompactForestLevelReadback.threshold {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback (E := E) (D := D) (L₀ := L₀) (L₁ := L₁) (input := input) (output := output) Pminus Pplus u δc δe B χ) (i : Fin (W.length+1)) : ℝ :=
  if i = W.ordered.zeroIndex then δc else δe

/-- Exact windows at every represented level, including the literal
central shift and non-relabelled signed endpoint data. -/
theorem CompactForestLevelReadback.native_windows {Pminus Pplus : StripData Ω}
    (W : CompactForestLevelReadback (E := E) (D := D) (L₀ := L₀) (L₁ := L₁) (input := input) (output := output) Pminus Pplus u δc δe B χ) (i : Fin (W.length+1)) :
    NativeSelectedBubbleWindows u W.ordered.subsequence (W.ordered.centre i)
      (W.threshold i) univ (W.punctures i) (W.limit i) := by
  by_cases hi : i = W.ordered.zeroIndex
  · subst i
    have h0 : W.ordered.centre W.ordered.zeroIndex = fun _ ↦ 0 := funext W.ordered.literal_zero
    simp only [CompactForestLevelReadback.threshold,CompactForestLevelReadback.punctures,
      CompactForestLevelReadback.limit,h0,↓reduceDIte,ite_true]
    exact W.centralWindows
  · simpa only [CompactForestLevelReadback.threshold,CompactForestLevelReadback.punctures,
      CompactForestLevelReadback.limit,hi,dite_false,ite_false] using (W.endPackets ⟨i,hi⟩).2.2

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_forest_level_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_forest_level_readback

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.native_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.native_windows

