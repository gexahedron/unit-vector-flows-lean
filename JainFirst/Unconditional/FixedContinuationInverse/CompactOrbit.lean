module
public import JainFirst.Unconditional.CompactEndInverse.Named
public import JainFirst.Unconditional.CompactEndInverse.Measured
public import JainFirst.Unconditional.FixedContinuationInverse.Application
import all JainFirst.NativeInterface.V2.Strips
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import JainFirst.Unconditional.CompactEndInverse.OrbitChart
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactActual
public import JainFirst.Unconditional.FixedContinuationChain.CompactOrdinary
public import JainFirst.Pairwise.NativeCompactPhysicalOriginalDirectional
public import JainFirst.Unconditional.CompactCompositionInverse.JointChart
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2TraceBound

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsCompactAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationUniversal
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout
public import JainFirst.Unconditional.ContinuationActualIndex.CompactChartReadout

/-! The measured index determines the index of the actual weighted translation operator. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Pairwise.NativeSelectedContinuationZeroCharts JainFirst.Pairwise.NativeSelectedContinuationUniversal

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open JainFirst.Unconditional.RelativeIdentityRegularity
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.FixedContinuationChain.Compact
  JainFirst.Unconditional.ContinuationActualIndexAttachment

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "ModelTarget[" n "]" => n → UnitSphere
local notation "Target" => ModelTarget[D]
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre A
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance fixedCompactOrbitFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local instance fixedCompactOrbitFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance fixedCompactOrbitJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "hω" => sphereProductForm_isSymplectic D
variable {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {K : Set ModelTarget[D]}


local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp (Triple →L[ℝ] Fibre) ∞ ν

variable {P : StripData (sphereProductForm D)} {δ : ℝ}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {planes : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
  {i o : HamiltonianChord P (range j₀) (range j₁)}


open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationActualIndex

theorem fixed_compact_orbit [Nonempty D]
    (low high : BraneData I Target) [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : low.Valid (hω).isNondegenerate)
    (hHigh : high.Valid (hω).isNondegenerate)
    {L₀ L₁ : Set Target} (hlow : low.support = L₀) (hhigh : high.support = L₁)
    {input output : HamiltonianChord P L₀ L₁} (v : Strip P input output)
    {gp gm : ℝ} (hp : AdmissibleWeight δ gp) (hm : AdmissibleWeight δ gm)
    (hSp : EndSpectralRealization P low high (chordFlow P 0) input gp)
    (hSm : EndSpectralRealization P low high (chordFlow P 0) output gm)
    (hv : v.Nonstationary) (hj : ContinuationStripFullEndJets v.toContinuation δ)
    (hreg : ActualStripStateRegular low high δ v)
    (hOne : Represents low high (endKey P output.val) (endKey P input.val)
      (signedSquareClass (stripLabels low.support high.support) false true v.map
        (fun t ↦ hlow.symm.subset (v.atLower t))
        (fun t ↦ hhigh.symm.subset (v.atUpper t))) 1) :
    RegularOrbit incl δ low high v := by
  obtain ⟨C,ξ,u,hξ,hactual,hValue,hker,hIndex,hDir⟩ :=
    named_compact_orbit low high hLow.2.1 hHigh.2.1 hlow hhigh v hp hm hSp hSm hv hj hreg
  refine ⟨C,ξ,u,hξ,hactual,hValue,hker,?_,hDir⟩
  have he := of_index low high P P input.val output.val v.map
    (fun t ↦ hlow.symm.subset (v.atLower t))
    (fun t ↦ hhigh.symm.subset (v.atUpper t))
    v.atOutput v.atInput hIndex
  obtain ⟨Z,hZ,hi⟩ := matched_indices low high hLow hHigh (N := 0)
    (left := fun _ ↦ endKey P output.val) (right := fun _ ↦ endKey P input.val)
    (B := fun _ ↦ signedSquareClass (stripLabels low.support high.support) false true v.map
      (fun t ↦ hlow.symm.subset (v.atLower t)) (fun t ↦ hhigh.symm.subset (v.atUpper t)))
    (l := fun _ ↦ 1) rfl rfl (fun j ↦ Fin.elim0 j) he (fun _ ↦ hOne)
  have heq : Z = 0 := Subtype.ext (by simpa using hZ)
  rw [heq,map_zero] at hi
  apply sub_eq_zero.mp
  simpa using hi

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
