module

public import JainFirst.Validation.OriginalCompactMatchedNamedCentre
public import JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutResidual
public import JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityData
import all JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection

/-! Restore the *measured* index on the very same regularity witness
from its own physical readout. The chart centre can lie at another
family parameter than the represented zero. Its end-jet input must
therefore apply to the centre, not just the represented solution. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold


namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "A" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × FeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance matchedRetainedReadoutRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance matchedRetainedReadoutRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance matchedRetainedReadoutRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance matchedRetainedReadoutRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance matchedRetainedReadoutRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance matchedRetainedReadoutContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local instance matchedRetainedReadoutFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local notation "form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D
local instance matchedKeptOSameRepresentedLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Pairwise.NativeSelectedContinuationUniversal

variable (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    {L₀ L₁ : Set Target}
    (input : HamiltonianChord Pplus L₀ L₁) (output : HamiltonianChord Pminus L₀ L₁)
    {δ gapPlus gapMinus : ℝ}

theorem compact_retained_readout_hasIndex
    (hl : low.Valid (hω).isNondegenerate) (hh : high.Valid (hω).isNondegenerate)
    (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus low high (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus low high (chordFlow Pminus 0) output gapMinus)
    (C : RetainedNativeChart (Z := Jet) family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ low) (fun _ ↦ high) input.val output.val)
    (g : ChartReadoutGeometry incl C)
    (hEnd : ContinuationStripFullEndJets C.centre δ) :
    HasIndex low high Pminus Pplus input.val output.val C.centre.map C.stateLinearization.index := by
  obtain ⟨R⟩ := physicalReadout_of_compact_features incl C.tube g.feature g.feature_smooth
    g.readout g.readout_smooth g.readout_eq_tube C.coefficients.background g.background_jet
    (fun q ↦ g.fibre_injective q 0 (mem_ball_self C.tube.radius_pos))
  exact (compact_named_centre_attached low high hl.2.1 hh.2.1 family C.centreParameter
    (C.lower_support chordStart) (C.upper_support chordStart)
    (input := input) (output := output) C.centre hWeightPlus hWeightMinus
    hSpecPlus hSpecMinus hEnd (L' := C.stateLinearization) R C.centre_map
    (C.lower_tangent 0 C.tube.zero_mem_core) (C.upper_tangent 0 C.tube.zero_mem_core)
    (nativeState_readout_of_coefficients (Z := Jet) C.coefficients)).2

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_retained_readout_hasIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compact_retained_readout_hasIndex

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
