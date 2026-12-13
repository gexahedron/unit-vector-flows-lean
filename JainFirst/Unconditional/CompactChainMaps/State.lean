module
public import JainFirst.Unconditional.CompactChainMaps.Face

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Energy
public import JainFirst.Unconditional.FixedContinuationFiniteness.Isolation
public import JainFirst.Unconditional.FixedContinuationFiniteness.Rigidity
public import JainFirst.Unconditional.FixedContinuationInverse.Patches
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! The actual retained chart isolates every regular index-zero member. -/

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

local instance ccStateFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

def Indexed (low high : BraneData IX X)
    (F : CompactContinuationFamily (E := E) Pm Pp) (p : HilbertParameters)
    (L₀ L₁ : Set X) (δ : ℝ) : Prop :=
  ∀ (i : HamiltonianChord Pp L₀ L₁) (o : HamiltonianChord Pm L₀ L₁)
    (u : ContinuationStrip (F.family.data p) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val),
    IndexedAt (Z := Z) F.family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ low) (fun _ ↦ high) i.val o.val (p,u.map)

theorem index_reading (hi : Indexed (Z := Z) low high F p L₀ L₁ δ)
    {i : HamiltonianChord Pp L₀ L₁} {o : HamiltonianChord Pm L₀ L₁} (u : Sol i o) :
    ∃ k, At u k ∧ 0 ≤ k ∧
      (k = 0 → Isolated (family := F.family) (a := p) u) := by
  obtain ⟨k,hk⟩ := state_index (Z := Z) low high u (hi i o u)
  refine ⟨k,hk,?_⟩
  obtain ⟨C,x,_,hd,hx,hm,hz,hf,ho,he,_⟩ := hk
  constructor
  · rw [← he,ContinuousLinearMap.index_of_surjective _ ho]
    exact Int.natCast_nonneg _
  · intro h
    exact isolated_native_map C u hd hx hm hz hf ho (he.trans h)

theorem member_bound [SimplyConnectedSpace X]
    (hl : low.support = L₀) (hh : high.support = L₁)
    (cl : Calibrated low) (ch : Calibrated high)
    (hv : low.Valid (hσ).isNondegenerate) (hw : high.Valid (hσ).isNondegenerate)
    (hm : Weights Pm low high L₀ L₁ δ) (hp : Weights Pp low high L₀ L₁ δ)
    (hi : Indexed (Z := Z) low high F p L₀ L₁ δ)
    (i : HamiltonianChord Pp L₀ L₁) (o : HamiltonianChord Pm L₀ L₁) :
    CompactBound (Z := Z) low high F.family δ p i o := by
  apply compact_bound low high F.family δ p i o hl hh hv hw cl ch (hi i o)
  intro w
  exact fullEndJets_of_endpointSuppliers (sm := 0) (sp := 1) (input := i) (output := o)
    (end_jets hm) (end_jets hp) (F.family.exact_negative p) (F.family.exact_positive p)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) w


end JainFirst.Unconditional.CompactChainMaps
