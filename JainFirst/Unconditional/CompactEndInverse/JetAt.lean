module
import all JainFirst.Unconditional.CompactCompositionInverse.Frozen
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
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

/-! Identify the actual coefficient on each three-component jet of the autonomous strip. -/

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

local instance compactAutonomyJetAtFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local instance compactAutonomyJetAtFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance compactAutonomyJetAtJetProper : ProperSpace Jet := by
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


open JainFirst.Pairwise.NativeRelativeContinuation

theorem compact_orbit_jet
    {family : AdmissibleContinuationFamily D₀ P P univ K}
    {a₀ : HilbertParameters} (hQ : family.data a₀ = ContinuationData.ofStripData P)
    (S : SpatialStripTube I (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → Y}
    {L : StripW1p δ planes 4 →L[ℝ] Y}
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (N : Symbol) (ha : ∀ᵐ z ∂ν, ∀ j : Triple,
      N z j = j.2.1 + C.statePrincipal z j.2.2 + C.statePotential z j.1) :
    ∀ᵐ z ∂ν, ∀ j : Triple, N z j = S.shiftedPairFirstJet
      (memberPointModel (ContinuationData.ofStripData P) z) (S.fullBoundedValue 0) z j := by
  filter_upwards [ha,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hn hz j
  have hFnear : (fun x : Fibre ↦ C.zeroth (a₀, C.background z, x)) =ᶠ[𝓝 (0 : Fibre)]
      S.continuationZerothResidualInFrame (family.data a₀) z := by
    filter_upwards [isOpen_ball.mem_nhds
      (mem_ball_self S.radius_pos : (0 : Fibre) ∈ ball 0 S.radius)] with x hx
    exact C.zeroth_native a₀ z hz x hx
  have he : (S.fullBoundedValue 0 : Point → Fibre) = fun _ ↦ 0 :=
    funext fun w ↦ DFunLike.congr_fun (map_zero S.fullBoundedValue) w
  rw [hn,he]
  change j.2.1 + C.principal (a₀,C.background z,0) j.2.2 +
    fderiv ℝ (fun x : Fibre ↦ C.zeroth (a₀,C.background z,x)) 0 j.1 = _
  rw [C.principal_native a₀ z hz 0 (mem_ball_self S.radius_pos),hFnear.fderiv_eq,hQ]
  exact frozen_jet S (AgreesAt.refl _ z) j

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
