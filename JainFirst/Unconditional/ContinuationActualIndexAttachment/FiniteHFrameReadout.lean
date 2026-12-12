module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHJointRelativeIndexInterop
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalFrameIndex
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingRegularAttachment
import all JainFirst.Pairwise.NativeSelectedContinuationSectionTube
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube

/-!
# Matching the actual two moving trace labels

The absolute tapered gauge acts on the outgoing profile. The retained
relative chart starts at its own zero-neck profile, which depends on
the direction. Both give exactly the original lower slice at time T.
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
local instance finiteHFrameReadoutTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finiteHFrameReadoutTraceSmooth : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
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
local instance framedMovingFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance

local instance framedMovingFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance framedMovingFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance framedMovingFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance framedMovingFeatureJetNormedSpace : NormedSpace ℝ FeatureJet := Prod.normedSpace
local instance framedMovingFeatureJetProper : ProperSpace FeatureJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ FeatureJet
local notation "PHeight" => originalHeightData hRef Up hUp axes (∅, false)
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

local instance retainedMovingFeatureDimension : FiniteDimensional ℝ (ReferenceFeature RD) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance

local instance framedMovingFeatureDimension : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  unfold CobordismFixedBoundaryFeatures
  infer_instance

theorem absoluteLowerGauge_eq_actualLower (forward : Bool) (T : ℝ) (c : ChordInterval) :
    (cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge PHeight (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))).continuationGaugeImage
      (planarGaugeDiffeomorph (D := RD) WB (finiteHTaperedClock forward T (c,chordStart))) =
        lowerSlice G φ edge hRef Up hUp WB axes forward T c := by
  let d := planarGaugeDiffeomorph (D := RD) WB (finiteHTaperedClock forward T (c,chordStart))
  let B := lowerBrane G φ edge PHeight (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
  let h := profile_smooth WB forward T c
  change { B with embedding := d ∘ lowerEmbedding G φ edge PHeight (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) } =
    { B with embedding := lowerEmbedding G φ edge PHeight h }
  have he : (d ∘ lowerEmbedding G φ edge PHeight (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) :
      (ℝ × (V → TrineLevel)) → Target) = lowerEmbedding G φ edge PHeight h := by
    funext x
    change planarGaugeMotion WB (finiteHTaperedClock forward T (c,chordStart))
      (lowerEmbedding G φ edge PHeight (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) x) = lowerEmbedding G φ edge PHeight h x
    have hc : finiteHTaperedClock forward T (c,chordStart) = compactClock forward T c := by
      simp [finiteHTaperedClock_apply]
    rw [hc]
    simp only [lowerEmbedding_apply,planarGaugeMotion]
    exact Prod.ext (Prod.ext (profile_eq_shear WB forward T c x.1) rfl) rfl
  rw [he]

theorem absoluteUpperGauge_eq_actualUpper (forward : Bool) (T : ℝ) (c : ChordInterval) :
    (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)).continuationGaugeImage
      (planarGaugeDiffeomorph (D := RD) WB (finiteHTaperedClock forward T (c,chordFinish))) =
        upperBrane edge hR s := by
  have hc : finiteHTaperedClock forward T (c,chordFinish) =
      sectionGaugeClock forward 0 T (c,chordFinish) := by
    simp [finiteHTaperedClock_apply,sectionGaugeClock]
  rw [hc]
  exact retainedReferenceUpperGauge_eq_actualUpper (edge := edge) W s forward T c

omit [Fact (R < 1 / 8)] in
theorem finiteH_indexReadout {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (forward : Bool) (S : SpatialStripTube Model (M := Target) δ planes) (T : ℝ)
    (C : FiniteHJointPhysicalReadout S T) :
    Nonempty (PhysicalReadout incl (relativeMovingTube WB forward S T T) Feature) := by
  refine ⟨⟨stripMap C.compactFeature,C.feature_smooth,C.readout,C.readout_smooth,?_,
    C.background,C.background_jet,?_⟩⟩
  · intro z hz a ha
    rw [C.readout_eq z hz a ha]
    exact congrArg incl (sectionGaugeMotion_reference WB forward T
      (stripParameter z.1,chordParameter z.2) (S.tube (z,a))).symm
  intro q hq
  exact (C.coefficientDomain (show (q,(0 : Fibre)) ∈ C.backgroundDomain ×ˢ ball 0 S.radius from
    ⟨C.background_mem hq,mem_ball_self S.radius_pos⟩)).1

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

theorem finiteH_retainedReadout
    (C : RetainedMovingReferenceReadout hQ W s p b Kplus Kminus bplus bminus p₀ u δ) :
    Nonempty (PhysicalReadout incl (relativeMovingTube WB forward C.tube p₀.1 p₀.1) (ReferenceFeature RD)) := by
  refine ⟨⟨C.feature,C.feature_smooth,C.readout,C.readout_smooth,?_,
    C.background,C.background_jet,?_⟩⟩
  · intro z hz a ha
    rw [C.readout_eq z hz a ha]
    exact congrArg incl (sectionGaugeMotion_reference WB forward p₀.1
      (stripParameter z.1,chordParameter z.2) (C.tube.tube (z,a))).symm
  intro q hq
  exact (C.coefficientDomain (show (q,(0 : Fibre)) ∈ C.backgroundDomain ×ˢ ball 0 C.tube.radius from
    ⟨C.background_mem hq,mem_ball_self C.tube.radius_pos⟩)).1

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
