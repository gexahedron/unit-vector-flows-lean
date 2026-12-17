module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Features
public import JainFirst.Unconditional.MovingEndFrames.Restored
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Data shared by all necks and the one completed equation at a given breaking length. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance movingEndChartLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance movingEndChartFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndChartProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)


/-- The tube radius, first jet bound, compact features and readout are fixed
before choosing the breaking length or the parameter increment. -/
structure EndBounds where
  radius : ℝ
  radius_pos : 0 < radius
  jetBound : ℝ
  jetBound_nonneg : 0 ≤ jetBound
  clock : C(Square,ℝ)
  frameSet : Set Base
  compact : IsCompact frameSet
  actual : ∀ f ∈ frameSet, ActualFrameFeature incl f
  readout : Base × Fibre → Ambient
  smooth : ContDiff ℝ ∞ readout
  at_zero : ∀ f ∈ frameSet, fiberDerivative readout (f,0) = f.2.2 ∧ readout (f,0) = f.2.1

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)


structure EndChart (B : EndBounds (D := D)) (P : C(Square,Target)) where
  frame : CobordismFixedBoundaryAmbientFrame incl (sectionGaugePhysicalMap W forward T₀ 0 P)
  lower : ∀ q, sectionGaugePhysicalMap W forward T₀ 0 P (q,chordStart) ∈ range j₀
  upper : ∀ q, sectionGaugePhysicalMap W forward T₀ 0 P (q,chordFinish) ∈ range j₁
  compact : CobordismFixedBoundaryCompactTube incl j₀ j₁
    (sectionGaugePhysicalMap W forward T₀ 0 P) frame.matrix
  radius_le : B.radius ≤ compact.radius
  readout : compact.smoothReadout = B.readout
  planes : Bool → ℝ → Submodule ℝ Fibre
  planes_eq : planes = cobordismFixedBoundaryTracePlanes j₀ j₁
    (sectionGaugePhysicalMap W forward T₀ 0 P) frame.frame lower upper
  raw : SpatialStripTube I (M := Target) δ planes
  raw_compact : raw.compactTube = compact.tube
  raw_zero : raw.map 0 = sectionGaugePhysicalMap W forward T₀ 0 P
  tube : SpatialStripTube I (M := Target) δ planes
  reference : tube = relativeMovingTube W forward raw 0 T₀
  radius : tube.radius = B.radius
  centre : tube.map 0 = P
  ends : ∀ x t, tube.map x (chordStart,t) = P (chordStart,t) ∧
    tube.map x (chordFinish,t) = P (chordFinish,t)
  sides : ∀ x ∈ tube.region, ∀ s,
    tube.map x (stripParameter s,chordStart) ∈
      cobordismFixedBoundaryLower (profile W forward T₀ (stripParameter s)) K₀ ∧
    tube.map x (stripParameter s,chordFinish) ∈ range j₁
  features : C(Square,Feature)
  features_eq : features = endFeatures B.clock (sectionGaugePhysicalMap W forward T₀ 0 P) frame
  features_mem : ∀ q, (features q).2 ∈ B.frameSet
  features_smooth : ContDiffOn ℝ ∞ (stripMap features) S₀
  jets : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap features) S₀ z‖ ≤ B.jetBound
  clock : ∀ z ∈ S₀, endClock (stripMap features z) =
    (continuationBoundedLength (|T₀|+2) z.1,z.2)
  read : ∀ z ∈ S₀, ∀ w ∈ ball (0 : Fibre) tube.radius,
    endReadout W forward T₀ B.readout (stripMap features z,w) = incl (tube.tube (z,w))

variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c

structure EndEquation (B : EndBounds (D := D)) (P : C(Square,Target))
    extends EndChart W forward j₀ j₁ K₀ T₀ δ B P where
  sectionMap : StripW1p δ planes 4 × ℝ → Y
  smooth : ContDiffOn ℝ ∞ sectionMap (tube.region ×ˢ (univ : Set ℝ))
  residual : ∀ x ∈ tube.core, ∀ σ ∈ Ioo (-1 : ℝ) 1,
    (sectionMap (x,σ) : Point → Fibre) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      (relativeMovingTube W forward tube T₀ (T₀+σ)).frame x z
        (continuationNativeResidual (Datum (T₀+σ))
          ((relativeMovingTube W forward tube T₀ (T₀+σ)).map x) z)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
