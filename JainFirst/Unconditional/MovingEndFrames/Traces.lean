module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Identify the actual tangent planes after both parameter-dependent shears. -/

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

local instance movingEndTracesLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance movingEndTracesFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndTracesProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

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

variable {B : EndBounds (D := D)}
    {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (A : EndChart W forward j₀ j₁ K₀ T₀ δ B P)

theorem reference_end_traces (hδ : 0 ≤ δ) :
    (∀ b ∈ A.tube.core, ∀ s v, A.tube.frame b (s,0) v ∈ A.planes false s ↔
      ((cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
        ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s,chordStart))).TangentAt
          (stripMap (A.tube.map b) (s,0)) v) ∧
    (∀ b ∈ A.tube.core, ∀ s v, A.tube.frame b (s,1) v ∈ A.planes true s ↔
      ((cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
        ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s,chordFinish))).TangentAt
          (stripMap (A.tube.map b) (s,1)) v) := by
  rcases A with ⟨Fr,lo,hi,T,hr,_,planes,hp,raw,hc,_,tube,href,hrad,_,_,_,_,_,_,_,_,_,_⟩
  subst planes
  subst tube
  have ha : raw.radius ≤ T.radius := (show raw.radius = B.radius from hrad).trans_le hr
  exact cobordismFixedBoundary_movingWeightedTube_sideTangents Fr T lo hi hδ raw hc ha
    (relativeContinuationTubeGauge W forward 0 T₀)

theorem end_lower_tangent (hδ : 0 ≤ δ)
    (T : ℝ) (b : StripW1p δ A.planes 4) (hb : b ∈ A.tube.core) (s : ℝ) (v : Fibre) :
    (relativeMovingTube W forward A.tube T₀ T).frame b (s, 0) v ∈ A.planes false s ↔
      ((cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
        ((relativeContinuationTubeGauge W forward 0 T).action (stripParameter s, chordStart))).TangentAt
          (stripMap ((relativeMovingTube W forward A.tube T₀ T).map b) (s, 0)) v := by
  let B := (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordStart))
  let _ : IsManifold B.model ∞ B.carrier := inferInstanceAs (IsManifold I₀ ∞ N₀)
  have hB : ContMDiff B.model I ∞ B.embedding :=
    ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordStart)).contMDiff.comp
      j₀.contMDiff
  have hz : (s, (0 : ℝ)) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  have h := A.tube.postcomposeContinuationGauge_tangentAt_displaced
    (relativeContinuationTubeGauge W forward T₀ T)
    (A.tube.core_subset_region hb) hz (A.planes false s) B hB ((reference_end_traces W forward j₀ j₁ K₀ T₀ δ A hδ).1 b hb s) v
  have hC : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  simpa only [relativeMovingTube, hC, B, referenceBraneImage_cocycle W forward] using h


theorem end_upper_tangent (hδ : 0 ≤ δ)
    (T : ℝ) (b : StripW1p δ A.planes 4) (hb : b ∈ A.tube.core) (s : ℝ) (v : Fibre) :
    (relativeMovingTube W forward A.tube T₀ T).frame b (s, 1) v ∈ A.planes true s ↔
      ((cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
        ((relativeContinuationTubeGauge W forward 0 T).action (stripParameter s, chordFinish))).TangentAt
          (stripMap ((relativeMovingTube W forward A.tube T₀ T).map b) (s, 1)) v := by
  let B := (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordFinish))
  let _ : IsManifold B.model ∞ B.carrier := inferInstanceAs (IsManifold I₁ ∞ N₁)
  have hB : ContMDiff B.model I ∞ B.embedding :=
    ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordFinish)).contMDiff.comp
      j₁.contMDiff
  have hz : (s, (1 : ℝ)) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  have h := A.tube.postcomposeContinuationGauge_tangentAt_displaced
    (relativeContinuationTubeGauge W forward T₀ T)
    (A.tube.core_subset_region hb) hz (A.planes true s) B hB ((reference_end_traces W forward j₀ j₁ K₀ T₀ δ A hδ).2 b hb s) v
  have hC : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  simpa only [relativeMovingTube, hC, B, referenceBraneImage_cocycle W forward] using h

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
