module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityMovingSelected

/-! Read the relative index of the actual retained native centre operators.
The geometric certificate belongs to the displayed native chart, so its
section, original-family parameter, Fredholm state block, onto joint block
and native zero homeomorphism remain together. No second chart is selected. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

set_option autoImplicit false
set_option Elab.async false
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
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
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
local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance nativeIndexFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance nativeIndexFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance nativeIndexFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance nativeIndexFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance nativeIndexFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance nativeIndexFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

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
local notation "Track" v:max => movingLowerTrack G edge hRef Up hUp WB axes v

/-- Attach the computed relative index to the centre state blocks of the
same retained native charts, including their original zero homeomorphisms.
The displayed geometry concerns these charts themselves; no replacement
physical section is selected during the index comparison. -/
theorem retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (a₀ : Bool → HilbertParameters)
    {input : HamiltonianChord Datum ((Track forward) chordFinish) High}
    {output : HamiltonianChord Datum ((Track forward) chordStart) High}
    (u : ∀ i, ContinuationStrip ((K i).family.data (a₀ i))
      (Track forward) (fun _ ↦ High) input.val output.val)
    (C : ∀ i, RetainedNativeChart (Z := Jet) (K i).family δ (Track forward) (fun _ ↦ High)
      (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := axes)
        hRef Up hUp WB forward)
      (regularityMovingUpperBrane (edge := edge) WB s forward) input.val output.val)
    (hParameter : ∀ i, (C i).centreParameter = a₀ i) :
    let Pheight := originalHeightData hRef Up hUp axes (∅,false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C+1)
    let jlo := lowerEmbedding G φ edge Pheight σ₀
    let jhi := upperEmbedding edge hR s
    (∀ i, RetainedNativeMovingGeometry WB forward jlo jhi LowerFibre (u i).map (C i)) →
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference WB (continuous_movingBoundaryClock forward)
        (continuous_movingBoundaryClock forward) (u false) (u true) LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
    (C false).stateLinearization.index - (C true).stateLinearization.index = (Native).maslov BOrig := by
  intro Pheight σ₀ jlo jhi hGeometry BOrig
  choose F T c Raw hvlo hvhi hPlanes hRawTube hRawRadius hOriginFrame hGauge hRadius
    hPhysical hc hBackground hRead hRotation using hGeometry
  have coefficients (i : Bool) : ContinuationSectionCoefficients (Z := Jet)
      (C i).tube (K i).family (a₀ i) (C i).sectionMap (C i).stateLinearization := by
    simpa only [hParameter i] using (C i).coefficients
  have hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  let B (η : ChordInterval) (side : Bool) : BraneData Model Target :=
    if side = true then (cobordismFixedBoundary_embeddingBrane jhi).continuationGaugeImage
      (planarGaugeDiffeomorph WB (taperedGaugeClock forward (η,chordFinish)))
    else (cobordismFixedBoundary_embeddingBrane jlo).continuationGaugeImage
      (planarGaugeDiffeomorph WB (taperedGaugeClock forward (η,chordStart)))
  have hBrane₀ (η : ChordInterval) : B η false =
      lowerBrane G φ edge Pheight (contDiff_movingProfile_at_boundary WB forward η) :=
    gaugeImage_outgoingLower_eq_movingLower G φ edge Pheight WB forward σ₀ η
  have hBrane₁ (η : ChordInterval) : B η true = upperBrane edge hR s :=
    gaugeImage_upper_eq_upper edge WB forward s η
  have hBraneLag (η : ChordInterval) (side : Bool) :
      hω.IsLagrangianEmbedding (B η side).model (B η side).embedding := by
    cases side
    · rw [hBrane₀]
      exact lowerBrane_isLagrangian G φ edge Pheight (contDiff_movingProfile_at_boundary WB forward η)
    · rw [hBrane₁]
      exact upperBrane_isLagrangian edge hR s
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  have hSupport (i side : Bool) (t : ℝ) :
      stripMap ((C i).tube.map 0) (t,edgeCoord side) ∈ (B (stripParameter t) side).support := by
    cases side
    · change (C i).tube.map 0 (stripParameter t,chordParameter (0 : ℝ)) ∈
        (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := axes)
          hRef Up hUp WB forward (stripParameter t)).support
      rw [hStart,(C i).lower_support]
      exact ((C i).full_sides 0 (C i).tube.zero_mem_region t).1
    · change (C i).tube.map 0 (stripParameter t,chordParameter (1 : ℝ)) ∈
        (regularityMovingUpperBrane (edge := edge) WB s forward (stripParameter t)).support
      rw [hFinish,(C i).upper_support]
      exact ((C i).full_sides 0 (C i).tube.zero_mem_region t).2
  have hTrace (i side : Bool) (t : ℝ) (w : Fibre) :
      (C i).tube.frame 0 (t,edgeCoord side) w ∈ (C i).planes side t ↔
        (B (stripParameter t) side).TangentAt (stripMap ((C i).tube.map 0) (t,edgeCoord side)) w := by
    cases side
    · exact (C i).lower_tangent 0 (C i).tube.zero_mem_core t w
    · exact (C i).upper_tangent 0 (C i).tube.zero_mem_core t w
  have hIndex := retainedK_originalCollaredRelativeIndex_of_originalPacketWeight hQ W s p b
    ordinaryAxes H aL hPacket he K a₀ u hω F hRotation (c false) (hc false)
    (fun i ↦ (C i).planes) (fun i ↦ (C i).tube) (fun i ↦ (C i).sectionMap)
    (fun i ↦ (C i).stateLinearization) coefficients T hRadius hPhysical hvlo hvhi
    hPlanes hBraneLag hSupport hTrace
  exact hIndex.2.2

/-- The original selected packet constructs a pair of genuine native atlas
charts and computes the relative index of their own centre state operators.
The original family, parameter, positive weight, complete ordered chords and
native zero homeomorphisms are retained together with the geometry. There is
no supplied chart, analytic loop or relative-index equality. -/
theorem exists_retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (a₀ : Bool → HilbertParameters)
    {input : HamiltonianChord Datum ((Track forward) chordFinish) High}
    {output : HamiltonianChord Datum ((Track forward) chordStart) High}
    (u : ∀ i, ContinuationStrip ((K i).family.data (a₀ i))
      (Track forward) (fun _ ↦ High) input.val output.val) :
    let Pheight := originalHeightData hRef Up hUp axes (∅,false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C+1)
    let jlo := lowerEmbedding G φ edge Pheight σ₀
    let jhi := upperEmbedding edge hR s
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference WB (continuous_movingBoundaryClock forward)
        (continuous_movingBoundaryClock forward) (u false) (u true) LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
    ∃ C : ∀ i, RetainedNativeChart (Z := Jet) (K i).family δ (Track forward) (fun _ ↦ High)
      (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := axes)
        hRef Up hUp WB forward)
      (regularityMovingUpperBrane (edge := edge) WB s forward) input.val output.val,
      (∀ i, (C i).centreParameter = a₀ i ∧ (C i).centre.map = (u i).map ∧
        RetainedNativeMovingGeometry WB forward jlo jhi LowerFibre (u i).map (C i)) ∧
      (C false).stateLinearization.index - (C true).stateLinearization.index =
        (Native).maslov BOrig := by
  intro Pheight σ₀ jlo jhi BOrig
  choose C hParameter hMap hGeometry using fun i ↦
    selectedMoving_retainedRegularChart_of_originalPacketWeight_withGeometry
      hQ W s p b ordinaryAxes H aL hPacket he (K i) (a₀ i) (u i)
  refine ⟨C,fun i ↦ ⟨hParameter i,hMap i,hGeometry i⟩,?_⟩
  exact retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight
    hQ W s p b ordinaryAxes H aL hPacket he K a₀ u C hParameter hGeometry

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
