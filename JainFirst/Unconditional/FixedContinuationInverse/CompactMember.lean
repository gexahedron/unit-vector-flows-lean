module
public import JainFirst.Unconditional.FixedContinuationInverse.Rigid
public import JainFirst.Unconditional.CompactCompositionInverse.Original

public import JainFirst.Unconditional.CompactCompositionInverse.Directional
public import JainFirst.Unconditional.CompactCompositionInverse.Selection
public import JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates
public import JainFirst.Pairwise.NativeNamedBraneCompactOriginalStateDirectional

/-! A residual choice keeps the regular weighted derivative and readout at the same state. -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Native.StripAnalysis
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "A" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × FeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance fixedCurrentRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fixedCurrentRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fixedCurrentRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance fixedCurrentRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance fixedCurrentRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance fixedCurrentContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local instance fixedCurrentFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance


local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

theorem residual_fixed_rigid [Nonempty D]
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : low.Valid (hω).isNondegenerate)
    (hHigh : high.Valid (hω).isNondegenerate)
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
        IndexedAt (Z := Jet) family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
          (fun _ ↦ low) (fun _ ↦ high) input.val output.val (a,u.map) ∧
        (AtIndex (Z := Jet) (family := family) (a := a) low high δ u 0 →
          ∃ B : StripLocation incl (Feature × Fibre) δ u (fun _ ↦ low) (fun _ ↦ high),
            (stripJetOperator 0 B.planes 4 (stripSmoothWeightSpliceSymbol B.coefficient δ)).IsInvertible) := by
  filter_upwards [residual_named_index_and_readout low high hLow hHigh family hlow hhigh
    input output hWeightPlus hWeightMinus hSpecPlus hSpecMinus hAllEnd] with a ha u
  obtain ⟨C,⟨hc,⟨g⟩⟩,hr⟩ := ha u
  refine ⟨⟨hLow,hHigh,C,hc,hr⟩,?_⟩
  intro hi
  obtain ⟨x,hd,hx,hm,hz,hf,hk,hs⟩ := hr
  let k := (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x).index
  have hat : AtIndex (Z := Jet) (family := family) (a := a) low high δ u k :=
    ⟨C,x,hc,hd,hx,hm,hz,hf,hs,rfl,hk⟩
  have hl (s) : u.map (s,chordStart) ∈ low.support := hlow.symm ▸ u.atLower s
  have hh (s) : u.map (s,chordFinish) ∈ high.support := hhigh.symm ▸ u.atUpper s
  have he : k = 0 := by
    have hu := state_index_difference low high hLow hHigh u u hl hh hl hh hat hi
    have hv := state_index_difference low high hLow hHigh u u hl hh hl hh hi hi
    simpa only [sub_zero] using hu.trans hv.symm
  exact rigid_member (X := Feature) hWeightPlus.1.le a u C x g hx hm (hAllEnd a u) hf hs he

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
