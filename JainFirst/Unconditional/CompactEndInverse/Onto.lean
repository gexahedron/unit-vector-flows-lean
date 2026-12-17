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

/-! Transfer regularity to the original centre of the autonomous continuation chart. -/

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

local instance compactAutonomyOntoFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local instance compactAutonomyOntoFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance compactAutonomyOntoJetProper : ProperSpace Jet := by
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


theorem compact_orbit_onto (v : Strip P i o)
    (hreg : ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) δ v)
    (hδ : 0 < δ)
    {m : C(Square, Target)} {A₀ : C(Square,Fibre →L[ℝ] A)}
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ m A₀)
    (S : SpatialStripTube I (M := Target) δ planes) (hTube : S.compactTube = T.tube)
    (hMap : S.map 0 = v.map)
    (hl : ∀ b ∈ S.core, ∀ s a, S.frame b (s,0) a ∈ planes false s ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (S.map b) (s,0)) a)
    (hu : ∀ b ∈ S.core, ∀ s a, S.frame b (s,1) a ∈ planes true s ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (S.map b) (s,1)) a)
    (f : StripW1p δ planes 4 → Y) (hf : ContDiffOn ℝ ∞ f S.region)
    (hr : ∀ b ∈ S.core, (f b : Point → Fibre) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • S.frame b z (stripResidual P (S.map b) z))
    (hFred : (fderiv ℝ f 0).IsFredholm) :
    Surjective (fderiv ℝ f 0) := by
  obtain ⟨r,hr₀,_,K,hK,hB⟩ := T.exists_uniform_weightedFrameNorm
    (by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
      exact norm_mvfderiv_sphereProductInclusion D) S hTube
  let N := S.region ∩ S.fullBoundedValue ⁻¹' ball 0 r
  have hOpen : IsOpen N :=
    S.region_isOpen.inter (isOpen_ball.preimage S.fullBoundedValue.continuous)
  have h0 : (0 : StripW1p δ planes 4) ∈ N := by
    refine ⟨S.zero_mem_region,?_⟩
    change S.fullBoundedValue 0 ∈ ball 0 r
    rw [_root_.map_zero]
    exact mem_ball_self hr₀
  have hReal := local_spatial_realization P i o S (cobordismFixedBoundary_embeddingBrane j₀)
    (cobordismFixedBoundary_embeddingBrane j₁) rfl rfl hδ f hf hr hl hu
    N hOpen inter_subset_left ⟨K,hK,fun b hb ↦ hB b hb.2⟩
  obtain ⟨X,hX,hXs⟩ := compact_spatial_hamiltonian P
  exact local_spatial_surjective P i o S
    (sphereProductInclusion D) (sphereProductInclusion_contMDiff D)
    (norm_mvfderiv_sphereProductInclusion D)
    (roundSpatialAmbientStructure D P.complexStructure)
    (roundSpatialAmbientStructure_apply_inclusion D P.complexStructure)
    (compact_spatial_structure P) X hX hXs _ _ v hreg f N inter_subset_left h0 hReal hMap hFred

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
