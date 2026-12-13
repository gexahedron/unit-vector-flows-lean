module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.State
public import JainFirst.Unconditional.CompactChainMaps.Tails
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Read the retained indices, stationarity and quotient isolation together on one matched chain. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactChainMaps

open Floer Floer.V4 Analysis NativeInterface.V2 Native.StripAnalysis JainFirst.Pairwise
  ContinuationData ContinuationEndJets ContinuationNearbyCoordinates
  ContinuationPreglueResidual ContinuationBreakingFrames
  CompactCompositionError CompactCompositionInverse CompactEndInverse
  RelativeParameterRegularity RelativeContinuationFredholm RelativeIdentityRegularity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 4096
set_option Elab.async false

variable {E : Type} [Fintype E] {R : RoundTrip E} {δ : ℝ}

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

open FixedContinuationChain.Compact ContinuationActualIndex.CompactEndGauge
  FixedContinuationFiniteness FixedContinuationFiniteness.CompactDebit
  FixedContinuationEnergy ContinuationChordEnds ContinuationChordMatching
  ContinuationEndWindowPassage Extraction.SmallEnergy ContinuationCentralEquationPassage
  EquationPassage ContinuationRemovable JainFirst.StripCompactness
  FixedContinuationInverse MeasureTheory
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {Pm Pp : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {F : CompactContinuationFamily (E := E) Pm Pp} {p : HilbertParameters}

local notation "Ends" => (fun b : Bool ↦ if b then Pp else Pm)
local notation "Sol" i:max o:max => ContinuationStrip (F.family.data p)
  (fun _ ↦ L₀) (fun _ ↦ L₁) (i).val (o).val
local notation "At" u:max k:max => AtIndex (Z := Z) (family := F.family) (a := p) low high δ u k

local instance ccLevelsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem read_levels
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (hN : EndReadings low high L₀ L₁ Pm δ)
    (hP : EndReadings low high L₀ L₁ Pp δ)
    {x : HamiltonianChord Pp L₀ L₁} {y : HamiltonianChord Pm L₀ L₁}
    (u : ℕ → Sol x y)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {Fam : ContinuationCentreFamily Pred N}
    {S : OrderedCentreRefinement Fam} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → X}
    (C : MatchedLevelChain Ends (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ (univ : Set X)) u S δc δe B χ Zc vc) :
    ∃ k : Fin (N+1) → ℤ, (∀ i, 0 ≤ k i) ∧
      At C.central.strip (k S.zeroIndex) ∧
      (k S.zeroIndex = 0 → Isolated (family := F.family) (a := p) C.central.strip) ∧
      (∀ i (hi : i ≠ S.zeroIndex), AutonomousAt low high δ (C.level ⟨i,hi⟩).strip (k i)) ∧
      (∀ i (hi : i ≠ S.zeroIndex), k i = 0 → (C.level ⟨i,hi⟩).strip.energy = 0) ∧
      (∀ i (hi : i ≠ S.zeroIndex), k i = 1 → OpenOrbit (C.level ⟨i,hi⟩).strip) := by
  obtain ⟨m,hm,hpos,hiso⟩ := index_reading hI
    (i := C.central.inChord) (o := C.central.outChord) C.central.strip
  have he (d : Bool) : EndReadings low high L₀ L₁ (Ends d) δ := by
    cases d
    · exact hN
    · exact hP
  choose q hq hn hz ho using
    (fun j : {i // i ≠ S.zeroIndex} ↦ he (C.level j).sign (C.level j).strip)
  let k := fun i : Fin (N+1) ↦ if hi : i = S.zeroIndex then m else q ⟨i,hi⟩
  have h0 : k S.zeroIndex = m := dite_eq_left rfl
  have hk (i : Fin (N+1)) (hi : i ≠ S.zeroIndex) : k i = q ⟨i,hi⟩ := dite_eq_right hi
  refine ⟨k,?_,h0.symm ▸ hm,fun h ↦ hiso (h0.symm.trans h),?_,?_,?_⟩
  · intro i
    by_cases h : i = S.zeroIndex
    · subst i
      rw [h0]
      exact hpos
    · rw [hk i h]
      exact hn _
  · intro i hi
    rw [hk i hi]
    exact hq _
  · intro i hi
    rw [hk i hi]
    exact hz _
  · intro i hi
    rw [hk i hi]
    exact ho _


end JainFirst.Unconditional.CompactChainMaps
