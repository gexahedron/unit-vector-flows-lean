module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Autonomous
public import JainFirst.Unconditional.CompactChainMaps.Energy
public import JainFirst.Unconditional.FixedContinuationInverse.Patches
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Both tests for an end orbit use the identical representative in the native quotient. -/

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

local instance ccTailsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

def OpenOrbit {i o : HamiltonianChord Pm L₀ L₁} (v : Strip Pm i o) : Prop :=
  ∃ hn : v.Nonstationary, IsOpen ({stripPoint Pm i o ⟨v,hn⟩} : Set (StripModuli i o))

def EndReadings (low high : BraneData IX X) (L₀ L₁ : Set X) (P : StripData σ)
    (δ : ℝ) : Prop :=
  ∀ {i o : HamiltonianChord P L₀ L₁} (v : Strip P i o),
    ∃ k, AutonomousAt low high δ v k ∧ 0 ≤ k ∧
      (k = 0 → v.energy = 0) ∧ (k = 1 → OpenOrbit v)

theorem readings [Nonempty (Dart E)] (hs : Supplied R δ) (hr : EndRegular R δ) :
    EndReadings R.transverse.low R.transverse.high R.lower R.upper R.base δ := by
  intro i o v
  obtain ⟨k,hk,hp,hz,ho⟩ := autonomous_index hs hr v
  refine ⟨k,hk,hp,hz,fun h ↦ ?_⟩
  obtain ⟨hn,_,hi⟩ := ho h
  exact ⟨hn,hi⟩

theorem orbit_reading [Nonempty (Dart E)] (hs : Supplied R δ) (hr : EndRegular R δ)
    {i o : R.Outer} (v : Strip R.base i o) (ho : OpenOrbit v) :
    v.Nonstationary ∧ ActualStripStateRegular R.transverse.low R.transverse.high δ v ∧
    OrbitOne R.transverse.low R.transverse.high R.transverse.low_support R.transverse.high_support v := by
  obtain ⟨hn,hi⟩ := ho
  obtain ⟨_,hk,_⟩ := (mark_iff_isolated hs hr v hn).2 hi
  exact ⟨hn,hr v,hk⟩


end JainFirst.Unconditional.CompactChainMaps
