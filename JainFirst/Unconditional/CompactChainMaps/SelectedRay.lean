module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Supply
public import JainFirst.Unconditional.CompactPhysicalCollar.Family
public import JainFirst.Unconditional.MovingChainMaps.Rays
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Compact
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Compact
public import JainFirst.Unconditional.CompactChainMaps.Bridge
public import JainFirst.Unconditional.CompactChainMaps.RigidInverse
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Both types of breaking use the very chart of the selected compact comparison. -/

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

local instance ccSelectedRayFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open MovingChainMaps ContinuationFiniteEnergy ContinuationSmoothRecovery CompactPhysicalCollar
  ContinuationBreakingPreglue ContinuationBreakingValueUniqueness ContinuationPhysicalPhase
  ContinuationEquationContinuity JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

set_option synthInstance.maxSize 2000

local notation "In" => HamiltonianChord Pp L₀ L₁
local notation "Out" => HamiltonianChord Pm L₀ L₁
local notation "Fib" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (Dart E → Vec3)
local notation "Feat" => (ℝ × CobordismFixedBoundaryFeatures Fib Amb)
local notation "Jet₁" => (Feat × (Point →L[ℝ] Feat))
local notation "Incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
attribute [local instance] assemblyJetProper

local instance ccSelectedRayMat : FiniteDimensional ℝ (Fib →L[ℝ] Amb) :=
  ContinuousLinearMap.finiteDimensional
local instance ccSelectedRayJet : ProperSpace Jet₁ := by
  let _ : FiniteDimensional ℝ Feat := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feat) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet₁

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open CompactPhysicalInverse

theorem rays_at_selection [Nonempty (Dart E)]
    (d : FrameData low high Pm Pp L₀ L₁)
    {hl : low.support = L₀} {hh : high.support = L₁}
    (wn : Weights Pm low high L₀ L₁ δ) (wp : Weights Pp low high L₀ L₁ δ)
    (ho : OrbitData low high L₀ L₁ Pm δ hl hh) (hi : OrbitData low high L₀ L₁ Pp δ hl hh)
    (hδ : 0 < δ) (h : IndexedDirection low high L₀ L₁ F δ p) :
    Rays (Z := Jet₁) low high F p δ L₀ L₁ := by
  obtain ⟨hb₀,hb₁,hv,hw,_,_,hm,hp,_,_⟩ := id d
  let _ := hv.1
  let _ := hw.1
  have hc := physical_collars low high hv hw hl hh F p hδ.le hm hp
  have he := physical_estimate low high hv hw hl hh F wp wn p
    (fixed_regular_of_indexed hδ.le h) hc hδ.le
  exact physical_rays d wn wp ho hi hδ he

def Simultaneous (R : RoundTrip E) (δ : ℝ) : Prop :=
  IndexedDirection R.transverse.low R.transverse.high R.lower R.upper R.forward δ R.bf ∧
  IndexedDirection R.transverse.low R.transverse.high R.lower R.upper R.reverse δ R.br

theorem simultaneous_swap (ht : Transverse R.transverse.low R.transverse.high R.base)
    (h : Simultaneous R δ) : Simultaneous (swap R ht) δ := ⟨h.2,h.1⟩

theorem orbit_at_end [Nonempty (Dart E)] (hs : Supplied R δ) (hr : EndRegular R δ) :
    OrbitData R.transverse.low R.transverse.high R.lower R.upper R.base δ
      R.transverse.low_support R.transverse.high_support := by
  intro i o v h
  exact orbit_reading hs hr v h

theorem forward_rays [Nonempty (Dart E)]
    (ht : Transverse R.transverse.low R.transverse.high R.base)
    (hs : Supplied R δ) (hδ : 0 < δ) (h : Simultaneous R δ)
    (hr : EndRegular R δ) (hm : EndRegular (swap R ht) δ) :
    Rays (Z := Jet₁) R.transverse.low R.transverse.high R.forward R.bf δ R.lower R.upper :=
  rays_at_selection (frame_data hs ht) hs.2.2.1.1 hs.2.2.2.1 (orbit_at_end hs hr)
    (orbit_at_end (supplied_swap hs ht) hm) hδ h.1

end JainFirst.Unconditional.CompactChainMaps
