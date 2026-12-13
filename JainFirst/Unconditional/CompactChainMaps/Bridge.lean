module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Supply
public import JainFirst.Unconditional.CompactPhysicalCollar.Family
public import JainFirst.Unconditional.MovingChainMaps.Rays
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Compact
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Compact
public import JainFirst.Unconditional.CompactChainMaps.Readback
public import JainFirst.Unconditional.CompactChainMaps.CollarEnergy
public import JainFirst.Unconditional.CompactPhysicalCoverage.Cover
public import JainFirst.Unconditional.CompactPhysicalInverse.Residual
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! The given regular index-zero comparison and each isolated endpoint orbit supply the actual covered ray. -/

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

local instance ccBridgeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local instance ccBridgeMat : FiniteDimensional ℝ (Fib →L[ℝ] Amb) :=
  ContinuousLinearMap.finiteDimensional
local instance ccBridgeJet : ProperSpace Jet₁ := by
  let _ : FiniteDimensional ℝ Feat := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feat) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet₁

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open CompactPhysicalInverse CompactPhysicalCoverage MovingTotalHomotopy

def OrbitData (low high : BraneData IX X) (L₀ L₁ : Set X) (P : StripData σ)
    (δ : ℝ) (hl : low.support = L₀) (hh : high.support = L₁) : Prop :=
  ∀ {i o : HamiltonianChord P L₀ L₁} (v : Strip P i o), OpenOrbit v →
    v.Nonstationary ∧ ActualStripStateRegular low high δ v ∧ OrbitOne low high hl hh v

theorem physical_rays (d : FrameData low high Pm Pp L₀ L₁)
    {hl : low.support = L₀} {hh : high.support = L₁}
    (wn : Weights Pm low high L₀ L₁ δ) (wp : Weights Pp low high L₀ L₁ δ)
    (ho : OrbitData low high L₀ L₁ Pm δ hl hh) (hi : OrbitData low high L₀ L₁ Pp δ hl hh)
    (hδ : 0 < δ)
    {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm] [FiniteDimensional ℝ Wm]
    [NormedAddCommGroup Wp] [NormedSpace ℝ Wp] [FiniteDimensional ℝ Wp]
    {Cm : ∀ x : Out, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
    {Cp : ∀ x : In, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}
    (he : PhysicalEstimate low high hl hh F p Cm Cp hδ.le) :
    Rays (Z := Jet₁) low high F p δ L₀ L₁ := by
  obtain ⟨hb₀,hb₁,hv,hw,_,_,hm,hp,fm,fp⟩ := id d
  let _ := hv.1
  let _ := hw.1
  constructor
  · intro i z o w u h
    obtain ⟨hu,hr,hk⟩ := ho u h
    obtain ⟨T,hT,Y,_,B,hB,hInv⟩ := (he i z w.val w.property).1 o u hu hr hk
    have ha := negativeExactCollar_of_fixed (L₀ := L₀) (L₁ := L₁) (F.family.exact_negative p)
    exact covered_ray_of_slice (T := T.toBreakingFrameFamily) (u := u) (shift := id)
      Y (hσ).isNondegenerate (inclusion_isometry (Dart E))
      (negative_readback d T hδ.le) (negative_energy d T hδ wn wp) hT
      (negative_residual_of_original_weight T.toNegativeBreakingFrames hδ.le wn.2 ha)
      (framed_inverse (side := false) (T := T.toBreakingFrameFamily) Y hB hInv)
      w.val.map _ (negative_follows (Cm z) w.val u T.preglue_at)
      (negative_physical_coverage low high hv hw hl hh F wp wn hm hp p T hδ.le Y)
  · intro i z o w u h
    obtain ⟨hu,hr,hk⟩ := hi u h
    obtain ⟨T,hT,Y,_,B,hB,hInv⟩ := (he z o w.val w.property).2 i u hu hr hk
    have ha := positiveExactCollar_of_fixed (L₀ := L₀) (L₁ := L₁) (F.family.exact_positive p)
    exact covered_ray_of_slice (T := T.toBreakingFrameFamily) (u := u) (shift := fun r : ℝ ↦ -r)
      Y (hσ).isNondegenerate (inclusion_isometry (Dart E))
      (positive_readback d T hδ.le) (positive_energy d T hδ wn wp) hT
      (positive_residual_of_original_weight T.toPositiveBreakingFrames hδ.le wp.2 ha)
      (framed_inverse (side := true) (T := T.toBreakingFrameFamily) Y hB hInv)
      w.val.map _ (positive_follows (Cp z) w.val u T.preglue_at)
      (positive_physical_coverage low high hv hw hl hh F wp wn hm hp p T hδ.le Y)

end JainFirst.Unconditional.CompactChainMaps
