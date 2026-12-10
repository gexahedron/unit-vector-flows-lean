module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutCompact
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityChartProperty
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
import all JainFirst.NativeInterface.V2.Strips

/-!
# Readout geometry retained through the original compact brane adapter

UNCOMPILED SOURCE CANDIDATE, outside production and contribution manifests.

The original chart producer is strengthened before applying the identical
support/brane casts. Its literal readout geometry stays inside the same
existential chart. The property-preserving residual theorem then retains that
certificate with the same off-centre regularity state, throughout the full
original native carrier. No chart or parameter is selected a second time.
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

theorem exists_braneCompactContinuation_regularChart_withReadoutGeometry
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hω).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hω).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus univ K) (a₀ : HilbertParameters)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus low high (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus low high (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a (v : ContinuationStrip (family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁)
      input.val output.val), ContinuationStripFullEndJets v δ) :
    ∃ C : RetainedNativeChart (Z := Jet) family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ low) (fun _ ↦ high) input.val output.val,
      C.centreParameter = a₀ ∧ C.centre.map = u.map ∧
      Nonempty (ChartReadoutGeometry incl C) := by
  subst L₀
  subst L₁
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hLowBrane : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hHighBrane : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁, cobordismFixedBoundary_embeddingBrane, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hLowRange : range ⇑j₀ = low.support := by
    simp only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  have hHighRange : range ⇑j₁ = high.support := by
    simp only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding, BraneData.support]
  let input' : HamiltonianChord Pplus (range j₀) (range j₁) :=
    ⟨input.val, hLowRange.symm ▸ input.property.1,
      hHighRange.symm ▸ input.property.2.1, input.property.2.2⟩
  let output' : HamiltonianChord Pminus (range j₀) (range j₁) :=
    ⟨output.val, hLowRange.symm ▸ output.property.1,
      hHighRange.symm ▸ output.property.2.1, output.property.2.2⟩
  let u' : ContinuationStrip (family.data a₀) (fun _ ↦ range ⇑j₀)
      (fun _ ↦ range ⇑j₁) input'.val output'.val :=
    { map := u.map
      atOutput := u.atOutput
      atInput := u.atInput
      atLower := fun t ↦ hLowRange.symm ▸ u.atLower t
      atUpper := fun t ↦ hHighRange.symm ▸ u.atUpper t
      smooth := u.smooth
      equation := u.equation
      finiteEnergy := u.finiteEnergy }
  have hEnd' : ContinuationStripFullEndJets u' δ := by
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, u'] using hEnd
  have hSpecPlus' : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input' gapPlus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecPlus
  have hSpecMinus' : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output' gapMinus := by
    rw [hLowBrane, hHighBrane]
    exact hSpecMinus
  have hLow' : (hω).isNondegenerate.IsLagrangianEmbedding low.model (j₀ : low.carrier → Target) := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hLow
  have hHigh' : (hω).isNondegenerate.IsLagrangianEmbedding high.model (j₁ : high.carrier → Target) := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding] using hHigh
  have hAllEnd' : ∀ a (v : ContinuationStrip (family.data a)
      (fun _ ↦ range ⇑j₀) (fun _ ↦ range ⇑j₁) input'.val output'.val),
      ContinuationStripFullEndJets v δ := by
    intro a v
    let v' : ContinuationStrip (family.data a) (fun _ ↦ low.support)
        (fun _ ↦ high.support) input.val output.val :=
      { map := v.map
        atOutput := v.atOutput
        atInput := v.atInput
        atLower := fun t ↦ hLowRange ▸ v.atLower t
        atUpper := fun t ↦ hHighRange ▸ v.atUpper t
        smooth := v.smooth
        equation := v.equation
        finiteEnergy := v.finiteEnergy }
    simpa only [ContinuationStripFullEndJets, ContinuationEndJetsAt,
      ContinuationGlobalClosedStripJets, v'] using hAllEnd a v'
  have hChart := exists_actualCompactContinuation_regularChart_withReadoutGeometry hω family a₀ j₀ j₁
    hLow' hHigh' input' output' u' hWeightPlus hWeightMinus hSpecPlus' hSpecMinus' hEnd' hAllEnd'
  dsimp only [input', output', u'] at hChart
  rw [hLowRange, hHighRange, hLowBrane, hHighBrane] at hChart
  exact hChart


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
  exact exists_braneCompactContinuation_regularChart_withReadoutGeometry low high hLow hHigh family a hlow hhigh u
    hWeightPlus hWeightMinus hSpecPlus hSpecMinus (hAllEnd a u) hAllEnd

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
