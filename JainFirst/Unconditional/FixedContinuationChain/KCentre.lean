module

public import JainFirst.Unconditional.FixedContinuationEnergy.KChart
public import JainFirst.Unconditional.FixedContinuationChain.KPiece

/-! Read the retained single-chart derivative with the same physical end correction on each face. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Unconditional.FixedContinuationChain
open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

open JainFirst.Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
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

local instance chainKCentreFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance chainKCentreRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance chainKCentreAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance chainKCentreSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance chainKCentreTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance chainKCentreSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance chainKCentreFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance chainKCentreFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance chainKCentreFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance chainKCentreFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance chainKCentreFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance chainKCentreFeatureJetProper : ProperSpace Jet := by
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

variable {forward : Bool}
  (K : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) forward)
  (δ : ℝ) (a : HilbertParameters)

local notation "Input" => HamiltonianChord Datum ((Track forward) chordFinish) High
local notation "Output" => HamiltonianChord Datum ((Track forward) chordStart) High
local notation "Sol" c:max x:max y:max => ContinuationStrip (K.family.data c)
  (Track forward) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)
local notation "P₀" => originalHeightData hRef Up hUp axes (∅,false)
local notation "hW" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (NativeCylindricalTestWindow.C WB + 1)
local notation "LowB" => regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge)
  (a := axes) hRef Up hUp WB forward
local notation "HighB" => regularityMovingUpperBrane (edge := edge) WB s forward
local notation "witness" x:max y:max => RetainedNativeChart (Z := Jet) K.family δ
  (Track forward) (fun _ ↦ High) LowB HighB (Subtype.val x) (Subtype.val y)

local notation "Lo" => cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge P₀ hW)
local notation "Hi" => cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "collar" u:max => Piece.ofPhysical WB (continuous_movingBoundaryClock forward) u
  LowerFibre High (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem moving_centre_piece
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) (cost : (ℝ × (ChordInterval → Target)) → ℝ)
    (hc : CommonCost WB Lo Hi cost)
    (input : Input) (output : Output) (C : witness input output)
    (hg : RetainedNativeMovingGeometry WB forward
      (lowerEmbedding G φ edge P₀ hW) (upperEmbedding edge hR s) LowerFibre C.centre.map C) :
    Piece.Indexed (Native) cost (collar C.centre) C.stateLinearization.index := by
  obtain ⟨F,T,c,Raw,hvlo,hvhi,hPlanes,_,_,_,_,hRadius,hPhysical,hc₀,_,_,hRotation⟩ := hg
  let Pheight := originalHeightData hRef Up hUp axes (∅,false)
  let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
    contDiff_cylindricalTestProfile (WB).H ((WB).C+1)
  let jlo := lowerEmbedding G φ edge Pheight σ₀
  let jhi := upperEmbedding edge hR s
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
  have hSupport (side : Bool) (t : ℝ) :
      stripMap (C.tube.map 0) (t,edgeCoord side) ∈ (B (stripParameter t) side).support := by
    cases side
    · change C.tube.map 0 (stripParameter t,chordParameter (0 : ℝ)) ∈
        (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := axes)
          hRef Up hUp WB forward (stripParameter t)).support
      rw [hStart,C.lower_support]
      exact (C.full_sides 0 C.tube.zero_mem_region t).1
    · change C.tube.map 0 (stripParameter t,chordParameter (1 : ℝ)) ∈
        (regularityMovingUpperBrane (edge := edge) WB s forward (stripParameter t)).support
      rw [hFinish,C.upper_support]
      exact (C.full_sides 0 C.tube.zero_mem_region t).2
  have hTrace (side : Bool) (t : ℝ) (w : Fibre) :
      C.tube.frame 0 (t,edgeCoord side) w ∈ C.planes side t ↔
        (B (stripParameter t) side).TangentAt (stripMap (C.tube.map 0) (t,edgeCoord side)) w := by
    cases side
    · exact C.lower_tangent 0 C.tube.zero_mem_core t w
    · exact C.upper_tangent 0 C.tube.zero_mem_core t w
  have hStat (d : Bool) (t : ChordInterval) :
      C.centre.map (face d,t) = C.centre.map (face d,chordStart) := by
    cases d
    · exact (C.centre.atOutput t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian Datum
          (retainedData_hamiltonian_zero hQ W s p b) output t).trans (C.centre.atOutput chordStart).symm)
    · exact (C.centre.atInput t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian Datum
          (retainedData_hamiltonian_zero hQ W s p b) input t).trans (C.centre.atInput chordStart).symm)
  obtain ⟨Qend,⟨A⟩,ht⟩ := retainedK_normalizedState_of_originalPacketWeight hQ W s p b
    ordinaryAxes H aL hPacket he K C.centreParameter C.centre hω F hRotation
    c hc₀ C.tube C.coefficients T hRadius hPhysical hvlo hvhi hPlanes hBraneLag hSupport hTrace
  exact retainedK_indexed_piece WB forward Lo Hi cost hc jlo jhi (Native)
    (originalCollaredNativeSections_lower G φ edge hRef Up hUp hR WB axes s)
    (originalCollaredNativeSections_upper G φ edge hRef Up hUp hR WB axes s)
    (collar C.centre) rfl F hRotation hStat hω hvlo hvhi C.planes hPlanes δ
    Qend _ C.stateLinearization A ht

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
