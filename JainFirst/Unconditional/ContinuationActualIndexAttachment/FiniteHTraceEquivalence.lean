module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHFrameReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionGaugeLocal
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
import all JainFirst.Pairwise.NativeSelectedContinuationSectionTube

/-!
# The same weighted trace conditions in both choices of coordinates
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.ContinuationActualIndexAttachment
  NativeRelativeContinuationMoving
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

set_option autoImplicit false
open JainFirst.Unconditional.RelativeContinuationFredholm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)

local notation "Feature" => Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "FeatureJet" => Feature × (Point →L[ℝ] Feature)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "edgeCoord" d:max => ite (d = true) (1 : ℝ) 0
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance finiteHTraceEquivalenceTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finiteHTraceEquivalenceTraceSmooth : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef Up hUp hR WB axes s
local notation "Track" f:max T:max => lowerTrack G edge hRef Up hUp WB axes f T

open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Unconditional.ContinuationActualIndexAttachment.Interop
open JainFirst.Pairwise.NativeSelectedContinuationSection

local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre Ambient
private local instance c0framedMovingFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance

private local instance c0framedMovingFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
private local instance c0framedMovingFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
private local instance c0framedMovingFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
private local instance c0framedMovingFeatureJetNormedSpace : NormedSpace ℝ FeatureJet := Prod.normedSpace
private local instance c0framedMovingFeatureJetProper : ProperSpace FeatureJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ FeatureJet
local notation "PHeight" => originalHeightData hRef Up hUp axes (∅, false)
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

private local instance c0retainedMovingFeatureDimension : FiniteDimensional ℝ (ReferenceFeature RD) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance

private local instance c0framedMovingFeatureDimension : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  unfold CobordismFixedBoundaryFeatures
  infer_instance

omit [Fact (R < 1 / 8)] in
theorem movingFrame_reference {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (forward : Bool) (S : SpatialStripTube Model (M := Target) δ planes) (T : ℝ)
    (z : Point) (hz : z ∈ Floer.closedStrip) :
    ((relativeMovingTube WB forward S T T).frame 0 z : Fibre ≃L[ℝ] Fibre) =
      (S.frame 0 z : Fibre ≃L[ℝ] Fibre) := by
  rw [center_frame z hz,center_frame z hz]
  exact S.postcomposeContinuationGauge_frame_eq_of_identity
    (relativeContinuationTubeGauge WB forward T T) z
    (fun y ↦ sectionGaugeMotion_reference WB forward T _ y) _ _

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (p₀ : ℝ × (HilbertParameters × HilbertParameters))
  {input output : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) axes forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) axes forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
  {δ : ℝ}

theorem finiteH_sameTraces
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Model (M := Target) δ planes) (hMap : S.map 0 = u.map)
    (hLo : ∀ t w, S.frame 0 (t,0) w ∈ planes false t ↔
      ((cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge PHeight (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))).continuationGaugeImage
        (planarGaugeDiffeomorph (D := RD) WB
          (finiteHTaperedClock forward p₀.1 (stripParameter t,chordStart)))).TangentAt
            (stripMap (S.map 0) (t,0)) w)
    (hHi : ∀ t w, S.frame 0 (t,1) w ∈ planes true t ↔
      ((cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)).continuationGaugeImage
        (planarGaugeDiffeomorph (D := RD) WB
          (finiteHTaperedClock forward p₀.1 (stripParameter t,chordFinish)))).TangentAt
            (stripMap (S.map 0) (t,1)) w)
    (C : RetainedMovingReferenceReadout hQ W s p b Kplus Kminus bplus bminus p₀ u δ) :
    SameTraces (relativeMovingTube WB forward S p₀.1 p₀.1)
      (relativeMovingTube WB forward C.tube p₀.1 p₀.1) := by
  intro t
  constructor
  · intro w
    have hc := RetainedMovingReferenceReadout.actualLowerTangent hQ W s p b
      Kplus Kminus bplus bminus p₀ u C p₀.1 0 C.tube.zero_mem_core t w
    have hs := hLo t w
    rw [relativeMovingTube_map_reference,C.map_zero] at hc
    rw [absoluteLowerGauge_eq_actualLower,hMap] at hs
    rw [movingFrame_reference W forward S p₀.1 (t,0) (left_mem_Icc.mpr zero_le_one)]
    exact hs.trans hc.symm
  intro w
  have hc := RetainedMovingReferenceReadout.actualUpperTangent hQ W s p b
    Kplus Kminus bplus bminus p₀ u C p₀.1 0 C.tube.zero_mem_core t w
  have hs := hHi t w
  rw [relativeMovingTube_map_reference,C.map_zero] at hc
  rw [absoluteUpperGauge_eq_actualUpper,hMap] at hs
  rw [movingFrame_reference W forward S p₀.1 (t,1) (right_mem_Icc.mpr zero_le_one)]
  exact hs.trans hc.symm

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
