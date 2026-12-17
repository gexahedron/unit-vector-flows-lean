module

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

/-! Bound the exact physical features using the clock and background of the selected chart. -/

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

local instance compactAutonomyMatrixBoundFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local instance compactAutonomyMatrixBoundFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance compactAutonomyMatrixBoundJetProper : ProperSpace Jet := by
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


theorem compact_feature_bound {m : C(Square, Target)}
    (F : CobordismFixedBoundaryAmbientFrame incl m)
    (hm : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap m) Floer.closedStrip)
    (clock : C(ChordInterval,ℝ)) (hClock : ∀ s, clock (stripParameter s) = continuationBoundedLength 1 s)
    (bg : Point →ᵇ Jet)
    (hbg : let ℓ : C(Square,ℝ) := ⟨clock ∘ Prod.fst, clock.continuous.comp continuous_fst⟩
      let χ := stripMap (ℓ.prodMk (cobordismFixedBoundaryFeature incl m F.matrix))
      ∀ z ∈ Floer.closedStrip, bg z = (χ z, fderivWithin ℝ χ Floer.closedStrip z)) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap (cobordismFixedBoundaryFeature incl m F.matrix)) Floer.closedStrip z‖ ≤ B := by
  let ℓ : C(Square, ℝ) := ⟨clock ∘ Prod.fst, clock.continuous.comp continuous_fst⟩
  let base : C(Square, Base) := cobordismFixedBoundaryFeature incl m F.matrix
  let χ : C(Square, Feature) := ℓ.prodMk base
  let p := ContinuousLinearMap.snd ℝ ℝ Base
  have hRawSmooth : ContDiffOn ℝ ∞ (stripMap base) Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures incl m F hm
  have hClockSmooth : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    change ContDiffOn ℝ ∞ (fun z : Point ↦ clock (stripParameter z.1)) Floer.closedStrip
    simp only [hClock]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hχ : ContDiffOn ℝ ∞ (stripMap χ) Floer.closedStrip := hClockSmooth.prodMk hRawSmooth
  refine ⟨_,?_,continuation_projectedFeature_firstJet_bound (stripMap χ) hχ bg hbg p⟩
  positivity

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
