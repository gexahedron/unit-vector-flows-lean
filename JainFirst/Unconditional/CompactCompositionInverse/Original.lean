module

public import JainFirst.Unconditional.CompactCompositionInverse.Directional
public import JainFirst.Unconditional.CompactCompositionInverse.Selection
public import JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates
public import JainFirst.Pairwise.NativeNamedBraneCompactOriginalStateDirectional

/-! A rigid solution retains its actual index, section, coefficient and directional inverses in a single regularity chart. -/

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

local instance compactRigidRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance compactRigidRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance compactRigidRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance compactRigidRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance compactRigidRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
local instance compactRigidContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "form" => sphereProductForm D
local notation "hω" => sphereProductForm_isSymplectic D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local instance compactRigidFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance


local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

structure RigidComponent (low high : BraneData (sphereProductModel D) (D → UnitSphere))
    {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
    {K : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus univ K)
    (a : HilbertParameters) (δ : ℝ)
    {L₀ L₁ : Set (D → UnitSphere)}
    {input output : C(ChordInterval,D → UnitSphere)}
    (u : ContinuationStrip (family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁) input output) where
  chart : RetainedNativeChart (Z := Jet) family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
    (fun _ ↦ low) (fun _ ↦ high) input output
  geometry : ChartReadoutGeometry incl chart
  state : StripW1p δ chart.planes 4
  member : (state,a) ∈ chart.stateDomain
  core : state ∈ chart.tube.core
  represented : chart.tube.map state = u.map
  endJets : ContinuationStripFullEndJets u δ
  zero : chart.sectionMap (state,a) = 0
  index : (fderiv ℝ (fun y ↦ chart.sectionMap (y,a)) state).index = 0
  symbol : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν
  value : ∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre, symbol z j =
    spatialCoefficientFirstJet (fun p ↦ chart.coefficients.principal (a,p))
      (fun p ↦ chart.coefficients.zeroth (a,p))
      (chart.coefficients.background z) (chart.tube.fullBoundedValue state z)
      (fderivWithin ℝ (fun q ↦ chart.tube.fullBoundedValue state q)
        Floer.closedStrip z (0,1)) j
  derivative : fderiv ℝ (fun q ↦ chart.sectionMap (q,a)) state = stripJetOperator δ chart.planes 4 symbol
  ds : ∀ᵐ z ∂ν, ∀ v : Fibre, symbol z (0,v,0) = v
  invertible : ∀ α, |α| ≤ δ →
    (stripJetOperator 0 chart.planes 4 (stripDirectionalSymbol symbol α)).IsInvertible

theorem residual_rigid_components [Nonempty D]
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
          Nonempty (RigidComponent low high family a δ u)) := by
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
  obtain ⟨N,hN,hD,hds,hinv⟩ :=
    exists_namedBraneCompactOriginalState_directional_rightInverse
      low high hLow.2.1 hHigh.2.1 family a hlow hhigh u hWeightPlus hWeightMinus
      hSpecPlus hSpecMinus (hAllEnd a u) hAllEnd g hx hm hs
  have hiN : (stripJetOperator δ C.planes 4 N).index = 0 := by
    rw [← hD]
    exact he
  exact ⟨⟨C,g,x,hd,hx,hm,hAllEnd a u,hz,he,N,hN,hD,hds,
    directional_inverse_of_index_zero C.planes N hWeightPlus.1.le hds hiN hinv⟩⟩

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
