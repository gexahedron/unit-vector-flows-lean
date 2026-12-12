module

public import JainFirst.Unconditional.FixedContinuationEnergy.KChart
public import JainFirst.Unconditional.FixedContinuationChain.KCentre
public import JainFirst.Unconditional.FixedContinuationChain.Represents

/-! Transfer the centre calculation to a given represented zero of the original one-way section. -/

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

local instance chainKActualFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance chainKActualRealRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance chainKActualAnalyticSphere : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance chainKActualSmoothSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance chainKActualTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance chainKActualSmoothTrace : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance chainKActualFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance chainKActualFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance chainKActualFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance chainKActualFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance chainKActualFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance chainKActualFeatureJetProper : ProperSpace Jet := by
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

theorem moving_actual_piece
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) (cost : (ℝ × (ChordInterval → Target)) → ℝ)
    (hc : CommonCost WB Lo Hi cost)
    (input : Input) (output : Output) (u : Sol a input output) {k : ℤ}
    (h : MovingAtIndex hQ W s p b K δ a input output u k) :
    Piece.Represents WB (Native) cost
      (movingBoundaryClock forward chordStart,fun t ↦ output.val t)
      (movingBoundaryClock forward chordFinish,fun t ↦ input.val t)
      (actualCollaredClass WB (continuous_movingBoundaryClock forward) u LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl)) k := by
  obtain ⟨C,x,hg,_,hx,hm,_,_,_,_,hk⟩ := h
  refine ⟨collar C.centre,Prod.ext rfl (funext C.centre.atOutput),
    Prod.ext rfl (funext C.centre.atInput),?_,?_⟩
  · rw [Piece.physical_class]
    exact actualCollaredClass_eq_of_retained_region WB (continuous_movingBoundaryClock forward)
      C u (C.tube.core_subset_region hx) hm LowerFibre High
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun η y ↦ planarGaugeMotion_lower_iff WB forward η y LowerFibre)
  · rw [hk]
    exact moving_centre_piece hQ W s p b K δ ordinaryAxes H aL hPacket he cost hc input output C hg

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
