module

public import JainFirst.Unconditional.ContinuationRemovable.CompactLimitInputWindow
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCompactPaperEndpoints

/-! Compact selected levels on the true fixed pair, ready for local
puncture removal. The exact ordered central and signed maps are retained,
together with their finite original energy and the same residual theorem. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Analysis ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000

section Compact

variable {E : Type} [Fintype E]

local notation "R2" => (ℝ × ℝ)
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)

/-- The same compact ordered witnesses, equipped with the exact native
removal packets on the physical compact target. No new subsequence,
punctures, concentration points or level maps are chosen. -/
def CompactOrderedPunctureRemovalLevels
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
    (∀ i, i ≠ S.zeroIndex → NativeChargedEscapingProfile ends left right target u δe B χ
      S.subsequence (S.centre i)) ∧
    (∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      ∀ s : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |s n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (s n))
          atTop (𝓝 0)) ∧
    OrderedNativeLevelEnergyBudget ends left right target u S δe B χ vc ∧
    OrderedPunctureRemovalPackets ends left right target univ u S δe B χ Zc vc

/-- The selected native energy budget discharges all original finite
energy assertions used for removal. Both ends are exactly autonomous at
their own original Hamiltonian, with the same literal fixed branes. -/
theorem compact_ordered_levels_puncture_removal_inputs
    {Pneg Ppos : StripData Ω} {D : ContinuationData Ω}
    {L₀ L₁ : Set X} {input output : C(ChordInterval, X)}
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {δc δe B χ : ℝ}
    (h : CompactOrderedContinuationLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ) :
    CompactOrderedPunctureRemovalLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ := by
  obtain ⟨N,F,S,Zc,vc,hCost,hCentral,hEnd,hResidual,hBudget⟩ := h
  have hK : IsCompact (univ : Set X) := isCompact_univ
  refine ⟨N,F,S,Zc,vc,hCost,hCentral,hEnd,hResidual,hBudget,?_⟩
  exact ordered_native_puncture_removal_packets
    (fun positive ↦ if positive then Ppos else Pneg) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
    u S hK (fun _ ↦ hK) (fun _ ↦ mapsTo_univ _ _) hCentral hBudget

/-- Exact statement for a single chosen compact family member, with its
actual lower/upper labels and complete input and output chords. -/
def CompactOrderedPunctureRemovalLevelsFor
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters) (L₀ L₁ : Set X) : Prop :=
  ∃ δc > 0, ∃ δe > 0, ∃ χ > 0,
    ∀ {input : HamiltonianChord Ppos L₀ L₁} {output : HamiltonianChord Pneg L₀ L₁}
      (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
      {B : ℝ}, (∀ n, (u n).energy ≤ B) →
        CompactOrderedPunctureRemovalLevels (Pneg := Pneg) (Ppos := Ppos) u δc δe B χ

/-- Consume the exact previous paper-endpoint factory on the same
compact selected member. In particular the compact true image and the
mixed original fixed-pair factories need no additional packet premise. -/
theorem compact_selected_ordered_puncture_removal_inputs
    {Pneg Ppos : StripData Ω} {F : CompactContinuationFamily (E := E) Pneg Ppos}
    {b : HilbertParameters} {L₀ L₁ : Set X}
    (h : CompactOrderedContinuationLevelsFor F b L₀ L₁) :
    CompactOrderedPunctureRemovalLevelsFor F b L₀ L₁ := by
  obtain ⟨δc,hδc,δe,hδe,χ,hχ,hLevel⟩ := h
  refine ⟨δc,hδc,δe,hδe,χ,hχ,?_⟩
  intro input output u B hB
  exact compact_ordered_levels_puncture_removal_inputs u (hLevel u hB)

end Compact

section Paper

open NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.OrdinaryStage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "X" => (Dart E → UnitSphere)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)

/-- Actual ordinary compact comparison on the original lower vertex
and upper stage supports, including the protected base branch. -/
theorem ordinary_stage_compact_puncture_removal_inputs
    {a₀ a₁ : Dart E → Vec3} {ε₀ ε₁ : ℝ}
    {H₀ : TrineAmbient.TrineKleinHilbertHeightFamily ε₀}
    {H₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
    {aL₀ aL₁ : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ a₀ H₀ aL₀) (P₁ : OrdinaryStageFamily G φ a₁ H₁ aL₁)
    (s : Finset E) (F : CompactContinuationFamily (P₀.data s) (P₁.data s)) (b : HilbertParameters) :
    CompactOrderedPunctureRemovalLevelsFor F b G.vertexConstraint (edgeStage s) :=
  compact_selected_ordered_puncture_removal_inputs
    (ordinary_stage_ordered_compact_continuation_levels G φ P₀ P₁ s F b)

/-- Actual ordinary compact comparison with a common selected Hamiltonian
seen on its one shared literal final-time fixed pair. -/
theorem ordinary_stage_compact_final_puncture_removal_inputs
    {a : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ P₁ : OrdinaryStageFamily G φ a H aL) (s : Finset E)
    (F : CompactContinuationFamily (chordFinalFrameData (P₀.data s) hΩ)
      (chordFinalFrameData (P₁.data s) hΩ)) (b : HilbertParameters) :
    CompactOrderedPunctureRemovalLevelsFor F b (chordFinalLower (P₀.data s) G.vertexConstraint)
      (edgeStage s) :=
  compact_selected_ordered_puncture_removal_inputs
    (ordinary_stage_ordered_compact_final_levels G φ P₀ P₁ s F b)

variable (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}

local notation "Uend" i:max => nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i
local notation "Moved" => originalMovedLower G hRef upper hUpper a

/-- Actual selected retained compact image problem, with all original
full endpoint chords and the entire fixed image upper brane. -/
theorem retained_compact_image_physical_puncture_removal_inputs
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (Q.data p₀ i) (Q.data p₁ i)) (b : HilbertParameters) :
    CompactOrderedPunctureRemovalLevelsFor F b G.vertexConstraint (Uend i).support :=
  compact_selected_ordered_puncture_removal_inputs
    (retained_compact_image_ordered_physical_levels G φ edge hR hQ p₀ p₁ i F b)

/-- Actual selected compact image problem in the literal common
time-one moved lower graph; no identification by an invented carrier. -/
theorem retained_compact_image_final_puncture_removal_inputs
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (p₀ p₁ : HilbertParameters) (i : Finset E × Bool)
    (F : CompactContinuationFamily (chordFinalFrameData (Q.data p₀ i) hΩ)
      (chordFinalFrameData (Q.data p₁ i) hΩ)) (b : HilbertParameters) :
    CompactOrderedPunctureRemovalLevelsFor F b Moved (Uend i).support :=
  compact_selected_ordered_puncture_removal_inputs
    (retained_compact_image_ordered_final_levels G φ edge hR hQ p₀ p₁ i F b)

/-- The two directions of the ordinary/retained physical compact
comparison on the literal unchanged false-index upper stage. -/
theorem ordinary_retained_false_physical_puncture_removal_inputs
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (F : CompactContinuationFamily
      (if forward then P.data s else Q.data p (s,false))
      (if forward then Q.data p (s,false) else P.data s)) (b : HilbertParameters) :
    CompactOrderedPunctureRemovalLevelsFor F b G.vertexConstraint (edgeStage s) :=
  compact_selected_ordered_puncture_removal_inputs
    (ordinary_retained_false_ordered_physical_levels G φ edge hR P hQ s p forward F b)

/-- The actual final-time mixed comparison when its moved lower label
is genuinely common, as proved for the selected ordinary height cases. -/
theorem ordinary_retained_false_final_puncture_removal_inputs
    {aOrd : Dart E → Vec3} {ε : ℝ} {H : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ aOrd H aL)
    (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
    (s : Finset E) (p : HilbertParameters) (forward : Bool)
    (hMoved : chordFinalLower (P.data s) G.vertexConstraint = Moved)
    (F : CompactContinuationFamily
      (if forward then chordFinalFrameData (P.data s) hΩ
        else chordFinalFrameData (Q.data p (s,false)) hΩ)
      (if forward then chordFinalFrameData (Q.data p (s,false)) hΩ
        else chordFinalFrameData (P.data s) hΩ)) (b : HilbertParameters) :
    CompactOrderedPunctureRemovalLevelsFor F b Moved (edgeStage s) :=
  compact_selected_ordered_puncture_removal_inputs
    (ordinary_retained_false_ordered_final_levels G φ edge hR P hQ s p forward hMoved F b)

end Paper

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_ordered_levels_puncture_removal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_ordered_levels_puncture_removal_inputs

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.compact_selected_ordered_puncture_removal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.compact_selected_ordered_puncture_removal_inputs

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordinary_stage_compact_puncture_removal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordinary_stage_compact_puncture_removal_inputs

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordinary_stage_compact_final_puncture_removal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordinary_stage_compact_final_puncture_removal_inputs

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.retained_compact_image_physical_puncture_removal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.retained_compact_image_physical_puncture_removal_inputs

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.retained_compact_image_final_puncture_removal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.retained_compact_image_final_puncture_removal_inputs

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordinary_retained_false_physical_puncture_removal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordinary_retained_false_physical_puncture_removal_inputs

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.ordinary_retained_false_final_puncture_removal_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.ordinary_retained_false_final_puncture_removal_inputs
