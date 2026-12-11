module

public import JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection
import all JainFirst.Pairwise.NativeSelectedContinuationOrdinaryToIncomingReadoutSelection
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
import all JainFirst.NativeInterface.V2.Strips

/-!
# Initial residual readout selection for the original named fixed branes

UNCOMPILED research source. The original compact constructor is reused from
the frozen ordinary-to-incoming initial adapter; its named-brane casts and
readout geometry are not copied or selected again here. Property-preserving
Sard retains that geometry inside the same chart/state existential at the
same parameter. This theorem feeds the concrete original ordinary, compact
physical and compact final family providers.

No weakly selected parameter or chart is strengthened retrospectively.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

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

local instance regularityCompactReadoutBranesRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance regularityCompactReadoutBranesRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance regularityCompactReadoutBranesRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance regularityCompactReadoutBranesRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance regularityCompactReadoutBranesRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance regularityCompactReadoutBranesContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local instance regularityCompactReadoutBranesFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local notation "form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Global regularity for all native solutions with the displayed original
fixed end paths. The actual compact chart is constructed at every solution;
no local-cover or regular-member premise remains. -/
theorem residual_braneCompactContinuation_regular_withReadoutGeometry
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus univ K)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    (input : HamiltonianChord Pplus L₀ L₁) (output : HamiltonianChord Pminus L₀ L₁)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus)
    (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus low high (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus low high (chordFlow Pminus 0) output gapMinus)
    (hAllEnd : ∀ a (v : ContinuationStrip (family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁)
      input.val output.val), ContinuationStripFullEndJets v δ) :
    ∀ᶠ a in residual HilbertParameters,
      ∀ u : ContinuationStrip (family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
          (fun _ ↦ low) (fun _ ↦ high) input.val output.val
          (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (a,u.map) := by
  apply residual_nativeRegularAtWithChart_of_retainedCharts
    (fun C ↦ Nonempty (ChartReadoutGeometry incl C))
  intro a u
  exact ordinaryIncoming_initial_namedChart low high hLow hHigh family a hlow hhigh u
    hWeightPlus hWeightMinus hSpecPlus hSpecMinus (hAllEnd a u) hAllEnd

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
