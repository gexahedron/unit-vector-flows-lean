module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingChart
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedTangents

/-!
# Construct the physical one-way charts and compute their relative index

The original packet and the two given continuation strips now suffice. The
physical tube, certified frame, full trace readbacks and coefficient record
are constructed by the maintained native section producer, at the exact
original positive weight and the two fixed original parameters. The preceding
relative-index theorem then computes the indices of these very derivatives.

No chart, rotation certificate, Fredholm property, end spectrum, analytic loop
or index equation is supplied. The conclusion retains the full original
Hilbert-family residual and the complete ordered chord maps. Its target is
the literal collared signed-difference class of the two supplied strips.

This constructs charts about those maps. It does not assert equality with a
derivative in an independently preselected native chart; that would require
a differentiable weighted chart-transition theorem.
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

local instance physicalIndexFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance physicalIndexFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance physicalIndexFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance physicalIndexFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance physicalIndexFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance physicalIndexFeatureJetProper : ProperSpace Jet := by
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

/-- Construct physical charts for every given original pair and prove the
paper's relative Fredholm--Maslov formula for their literal fixed-parameter
derivatives. All geometric and analytic chart inputs of the retained-operator
theorem are now conclusions of the original native producers. -/
theorem exists_retainedK_originalPhysicalRelativeIndex_of_originalPacketWeight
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
    let Pheight := originalHeightData hRef Up hUp axes (∅, false)
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference WB (continuous_movingBoundaryClock forward)
        (continuous_movingBoundaryClock forward) (u false) (u true) LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
    ∃ (planes : Bool → Bool → ℝ → Submodule ℝ Fibre)
      (S : ∀ i, SpatialStripTube Model (M := Target) δ (planes i))
      (Ψ : ∀ i, StripW1p δ (planes i) 4 × HilbertParameters → StripLp (E := Fibre) 4)
      (L : ∀ i, StripW1p δ (planes i) 4 →L[ℝ] StripLp (E := Fibre) 4)
      (dParam : Bool → HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
      (∀ i, (S i).map 0 = (u i).map ∧
        (∀ x t, (S i).map x (chordStart,t) = output.val t ∧
          (S i).map x (chordFinish,t) = input.val t) ∧
        (∀ x ∈ (S i).region, ∀ t,
          (S i).map x (stripParameter t,chordStart) ∈ (Track forward) (stripParameter t) ∧
          (S i).map x (stripParameter t,chordFinish) ∈ High) ∧
        (∀ x ∈ (S i).core, ∀ t v, (S i).frame x (t,0) v ∈ planes i false t ↔
          (lowerBrane G φ edge Pheight (contDiff_movingProfile_at_boundary WB forward (stripParameter t))).TangentAt
            (stripMap ((S i).map x) (t,0)) v) ∧
        (∀ x ∈ (S i).core, ∀ t v, (S i).frame x (t,1) v ∈ planes i true t ↔
          (upperBrane edge hR s).TangentAt (stripMap ((S i).map x) (t,1)) v) ∧
        ContDiffOn ℝ ∞ (Ψ i) ((S i).region ×ˢ (univ : Set HilbertParameters)) ∧
        Ψ i (0,a₀ i) = 0 ∧ HasFDerivAt (fun x ↦ Ψ i (x,a₀ i)) (L i) 0 ∧
        HasFDerivAt (Ψ i) ((L i).coprod (dParam i)) (0,a₀ i) ∧
        Nonempty (ContinuationSectionCoefficients (Z := Jet) (S i) (K i).family (a₀ i) (Ψ i) (L i)) ∧
        (∀ x ∈ (S i).core, ∀ a,
          Ψ i (x,a) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
            (S i).frame x z (continuationNativeResidual ((K i).family.data a) ((S i).map x) z)) ∧
        (∀ x ∈ (S i).core, ∀ a, Ψ i (x,a) = 0 ↔
          ∀ z ∈ Floer.openStrip, continuationNativeResidual ((K i).family.data a) ((S i).map x) z = 0)) ∧
      (fderiv ℝ (fun x ↦ Ψ false (x,a₀ false)) 0).IsFredholm ∧
      (fderiv ℝ (fun x ↦ Ψ true (x,a₀ true)) 0).IsFredholm ∧
      (fderiv ℝ (fun x ↦ Ψ false (x,a₀ false)) 0).index -
        (fderiv ℝ (fun x ↦ Ψ true (x,a₀ true)) 0).index = (Native).maslov BOrig := by
  intro Pheight BOrig
  let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
    contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
  let jlo := lowerEmbedding G φ edge Pheight σ₀
  let jhi := upperEmbedding edge hR s
  have hlo : range jlo = cobordismFixedBoundaryLower (WB).outgoingProfile LowerFibre :=
    lowerEmbedding_range G φ edge Pheight σ₀
  have hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  obtain ⟨g,_hOut,_hIn,_hChord,gap,hWeight,_hSpectra⟩ :=
    exists_selectedMoving_signedSpectra_of_originalPacketWeight hQ W s p b ordinaryAxes H aL
      hPacket he (K false) (a₀ false) (u false)
  have hδ : 0 ≤ δ := (hWeight false).1.le
  obtain ⟨_,_,_,_,_,hOutgoing,hIncoming,_,_,_,_⟩ := hPacket
  have hEnd (i : Bool) : ContinuationStripFullEndJets (u i) δ := by
    obtain ⟨rp,rn,hrp,hrn,hδp,hδn,hp,hn,_,_⟩ :=
      actualBufferedRetainedContinuationEndJetWitnesses hQ W s p b (hOutgoing s)
        (hIncoming s he) (K i) (a₀ i) (u i)
    exact ⟨rp,rn,hrp,hrn,hδp,hδn,hp,hn,continuationGlobalClosedStripJets_of_twoEnds (u i)
      input.property.2.2.1 output.property.2.2.1 hrp hrn hp hn⟩
  have hCharts (i : Bool) :=
    exists_planarGauge_nativeContinuationSection_withGeometry WB forward jlo jhi LowerFibre hlo
      hω (K i).family (a₀ i) (u i) hδ (hEnd i)
  choose planes S Ψ L dParam hMap hEnds hSides hSide₀ hSide₁ hSmooth hZero hL hTotal
    hState hParam hResidual hZeroIff hGeometry using hCharts
  choose F T c Raw hvlo hvhi C hPlanes hRaw hRawRadius hOriginFrame hGauge hRadius
    hTube hc hBackground hRead hRotation using hGeometry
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
  have hSupport₀ (η : ChordInterval) : (B η false).support = (Track forward) η := by
    rw [hBrane₀]
    exact lowerBrane_support G φ edge Pheight (contDiff_movingProfile_at_boundary WB forward η)
  have hSupport₁ (η : ChordInterval) : (B η true).support = High := by
    rw [hBrane₁]
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  have hSupport (i side : Bool) (t : ℝ) :
      stripMap ((S i).map 0) (t,edgeCoord side) ∈ (B (stripParameter t) side).support := by
    cases side
    · change (S i).map 0 (stripParameter t,chordParameter (0 : ℝ)) ∈ (B (stripParameter t) false).support
      rw [hStart,hSupport₀]
      exact (hSides i 0 (S i).zero_mem_region t).1
    · change (S i).map 0 (stripParameter t,chordParameter (1 : ℝ)) ∈ (B (stripParameter t) true).support
      rw [hFinish,hSupport₁]
      exact (hSides i 0 (S i).zero_mem_region t).2
  have hTrace (i side : Bool) (t : ℝ) (w : Fibre) :
      (S i).frame 0 (t,edgeCoord side) w ∈ planes i side t ↔
        (B (stripParameter t) side).TangentAt (stripMap ((S i).map 0) (t,edgeCoord side)) w := by
    cases side
    · exact hSide₀ i 0 (S i).zero_mem_core t w
    · exact hSide₁ i 0 (S i).zero_mem_core t w
  obtain ⟨hFred₀,hFred₁,hIndex⟩ :=
    retainedK_originalCollaredRelativeIndex_of_originalPacketWeight hQ W s p b ordinaryAxes H aL
      hPacket he K a₀ u hω F hRotation (c false) (hc false) planes S Ψ L C T hRadius hTube
      hvlo hvhi hPlanes hBraneLag hSupport hTrace
  refine ⟨planes,S,Ψ,L,dParam,?_,?_,?_,?_⟩
  · intro i
    refine ⟨hMap i,hEnds i,hSides i,?_,?_,hSmooth i,hZero i,hL i,hTotal i,⟨C i⟩,?_,hZeroIff i⟩
    · intro x hx t w
      rw [← hBrane₀ (stripParameter t)]
      exact hSide₀ i x hx t w
    · intro x hx t w
      rw [← hBrane₁ (stripParameter t)]
      exact hSide₁ i x hx t w
    · exact fun x hx a ↦ (hResidual i x hx a).2
  · rwa [(hL false).fderiv]
  · rwa [(hL true).fderiv]
  · simpa only [(hL false).fderiv,(hL true).fderiv] using hIndex

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalPhysicalRelativeIndex_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedK_originalPhysicalRelativeIndex_of_originalPacketWeight

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
