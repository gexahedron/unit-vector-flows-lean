module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRegularIndex
public import JainFirst.Unconditional.ContinuationCollaredMaslov.SelectedApplication

/-! Fix the original two endpoint charts before the auxiliary parameters.
For the same represented solutions the state index difference is the
geometric Maslov number on every pair of sufficiently late cap cuts. -/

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

open JainFirst.Unconditional.ContinuationCollaredClass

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

local instance cappedStateIndexFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance cappedStateIndexRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance cappedStateIndexAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance cappedStateIndexSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance cappedStateIndexTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance cappedStateIndexSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance nativeCappedIndexFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance nativeCappedIndexFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance nativeCappedIndexFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance nativeCappedIndexFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance nativeCappedIndexFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance nativeCappedIndexFeatureJetProper : ProperSpace Jet := by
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

theorem selectedContinuation_stateIndex_cappedMaslov
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (input : HamiltonianChord Datum
      ((Track forward) chordFinish) High)
    (output : HamiltonianChord Datum
      ((Track forward) chordStart) High) :
    ∃ (n : ℕ) (ψminus ψplus : PartialDiffeomorph Model 𝓘(ℝ, BoundaryCoordinates n)
      Target (BoundaryCoordinates n) ∞),
      ∃ (_Gminus : CenteredBoundaryGeometry ψminus (output.val chordStart)
          ((Track forward) chordStart) High)
        (_Gplus : CenteredBoundaryGeometry ψplus (input.val chordStart)
          ((Track forward) chordFinish) High),
      ∀ (a : Bool → HilbertParameters)
        (u : ∀ i, ContinuationStrip (K.family.data (a i))
          (Track forward) (fun _ ↦ High) input.val output.val),
        ∃ (capsU : FullProductEndpointCaps WB forward (u false) LowerFibre High ψminus ψplus)
          (capsV : FullProductEndpointCaps WB forward (u true) LowerFibre High ψminus ψplus),
        ∃ (hSewnU : capsU.SewnReadbacks WB) (hSewnV : capsV.SewnReadbacks WB),
        ∃ N : ℕ,
        ∀ (C : Bool → RetainedNativeChart (Z := Jet) K.family δ (Track forward) (fun _ ↦ High)
          (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := axes)
            hRef Up hUp WB forward)
          (regularityMovingUpperBrane (edge := edge) WB s forward) input.val output.val)
        (x : ∀ i, StripW1p δ (C i).planes 4)
        (_hCore : ∀ i, x i ∈ (C i).tube.core)
        (_hMap : ∀ i, (C i).tube.map (x i) = (u i).map)
        (_hSameIndex : ∀ i,
          (fderiv ℝ (fun y ↦ (C i).sectionMap (y,a i)) (x i)).index =
            (C i).stateLinearization.index),
        let Pheight := originalHeightData hRef Up hUp axes (∅,false)
        let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
          contDiff_cylindricalTestProfile (WB).H ((WB).C+1)
        let jlo := lowerEmbedding G φ edge Pheight σ₀
        let jhi := upperEmbedding edge hR s
        (∀ i, RetainedNativeMovingGeometry WB forward jlo jhi LowerFibre (C i).centre.map (C i)) →
          ∀ j ≥ N, ∀ k ≥ N,
          ∃ hclosed : PolygonClass.boundary (X := TopCat.of Target) Labels
              ((capsU.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU j).polygonClass -
                (capsV.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnV k).polygonClass) = 0,
            (fderiv ℝ (fun y ↦ (C false).sectionMap (y,a false)) (x false)).index -
                (fderiv ℝ (fun y ↦ (C true).sectionMap (y,a true)) (x true)).index =
              (Native).maslov
              ⟨(capsU.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnU j).polygonClass -
                (capsV.cappedWindow WB (fun _ ↦ rfl) (fun _ ↦ rfl) hSewnV k).polygonClass, hclosed⟩ := by
  obtain ⟨n,ψminus,ψplus,Gminus,Gplus,h⟩ :=
    selectedContinuation_geometricMaslov_of_originalPacketWeight hQ W s p b
      ordinaryAxes F aL hWeight he K input output
  refine ⟨n,ψminus,ψplus,Gminus,Gplus,fun a u ↦ ?_⟩
  obtain ⟨capsU,capsV,hSewnU,hSewnV,N,hN⟩ := h (a false) (a true) (u false) (u true)
  refine ⟨capsU,capsV,hSewnU,hSewnV,N,?_⟩
  intro C x hCore hMap hIndex Pheight σ₀ jlo jhi hGeometry j hj k hk
  obtain ⟨hclosed,heq⟩ := hN j hj k hk
  refine ⟨hclosed,?_⟩
  exact (retainedK_originalNativeRelativeIndex_of_regularStates hQ W s p b
    ordinaryAxes F aL hWeight he (fun _ ↦ K) C a u x hCore hMap hIndex hGeometry).trans heq.symm

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
