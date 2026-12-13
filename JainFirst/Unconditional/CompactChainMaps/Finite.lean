module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Levels
public import JainFirst.Unconditional.CompactChainMaps.Limit
public import JainFirst.Unconditional.CompactChainMaps.Matched
public import JainFirst.Validation.OriginalCompactFixedMatchedEnergy
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Finiteness at index zero for a fixed compact continuation on the retained branes. -/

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

local instance ccFiniteFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem finite_member [Nonempty (Dart E)] [SimplyConnectedSpace X]
    (d : FrameData low high Pm Pp L₀ L₁)
    (cl : Calibrated low) (ch : Calibrated high)
    (wn : Weights Pm low high L₀ L₁ δ) (wp : Weights Pp low high L₀ L₁ δ)
    (hI : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (hN : EndReadings low high L₀ L₁ Pm δ)
    (hP : EndReadings low high L₀ L₁ Pp δ)
    (x : HamiltonianChord Pp L₀ L₁) (y : HamiltonianChord Pm L₀ L₁) :
    Finite {v : Sol x y // At v 0} := by
  obtain ⟨δc,hδc,δe,_,χ,hχ,h⟩ := matched F p d
  obtain ⟨_,_,hv,hw,hl,hh,_,_,_,_⟩ := id d
  obtain ⟨B,hB⟩ := (member_bound hl hh cl ch hv hw wn wp hI x y).2 0
  apply finite_from_extraction (family := F.family) (a := p)
  intro u hu
  have hb (n) := hB (u n) (hu n)
  obtain ⟨N,Fam,S,Zc,vc,_,_,_,hres,_,C,hm⟩ := h (input := x) (output := y) u hb
  obtain ⟨k,hn,hc,his,ha,hstat,_⟩ := read_levels hI hN hP (x := x) (y := y) u C
  have hE := compact_fixed_matched_energy (Z := Z) low high F p δ hv hw cl ch hl hh
    (end_jets wn) (end_jets wp) (input := x) (output := y) u C hm hu k hc ha
  have hf := (hσ).isNondegenerate
  have he := energy_at_center C hf k hn hstat hE
  obtain ⟨hi,ho,ht⟩ := central_limit (F := F) (p := p) d (x := x) (y := y) u C
    hb hres hχ hδc hm he
  exact ⟨S.subsequence,C.central.strip.map,S.strict_subsequence,
    equal_eventually C.central.strip hi ho (his (zero_indices C hf k hn hE _))
      (fun n ↦ u (S.subsequence n)) ht⟩


end JainFirst.Unconditional.CompactChainMaps
