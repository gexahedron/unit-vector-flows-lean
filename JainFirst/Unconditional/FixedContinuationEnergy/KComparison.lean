module

public import JainFirst.Unconditional.FixedContinuationEnergy.KChart

/-! Compare any two represented zeros in their own charts and at their
own perturbation parameters. They have the same endpoints and clock. -/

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

local instance kEnergyDifferenceFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance kEnergyDifferenceRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance kEnergyDifferenceAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance kEnergyDifferenceSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance kEnergyDifferenceTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance kEnergyDifferenceSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance kEnergyDifferenceFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance kEnergyDifferenceFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance kEnergyDifferenceFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance kEnergyDifferenceFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance kEnergyDifferenceFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance kEnergyDifferenceFeatureJetProper : ProperSpace Jet := by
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

theorem moving_index_comparison
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters)
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (he : edge ∉ s) (input : Input) (output : Output)
    (c : Bool → HilbertParameters) (u : ∀ i, Sol (c i) input output) (k : Bool → ℤ)
    (hu : ∀ i, MovingAtIndex hQ W s p b K δ (c i) input output (u i) (k i)) :
    k false - k true = (Native).maslov
      (actualCollaredClosedDifference WB (continuous_movingBoundaryClock forward)
        (continuous_movingBoundaryClock forward) (u false) (u true) LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl) := by
  unfold MovingAtIndex at hu
  choose C x hG hS hx hm hz hf hs hi hI using hu
  have hr := retainedK_originalNativeRelativeIndex_of_regularStates hQ W s p b
    ordinaryAxes F aL hWeight he (fun _ ↦ K) (input := input) (output := output)
    C c u x hx hm (fun i ↦ (hi i).trans (hI i)) hG
  rw [← hi false, ← hi true]
  exact hr

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
