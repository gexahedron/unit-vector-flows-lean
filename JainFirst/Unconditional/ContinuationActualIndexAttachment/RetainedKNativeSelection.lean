module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRegularIndex

/-! Native regular selection with the original relative Maslov formula.
The selected chart retains the geometry used to compute its centre index;
the same chart then represents every nearby regular member. The exact
native family, positive weight, complete endpoints and actual derivative
survive the full-carrier selection. -/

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

local instance nativeSelectionFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance nativeSelectionFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance nativeSelectionFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance nativeSelectionFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance nativeSelectionFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance nativeSelectionFeatureJetProper : ProperSpace Jet := by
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

/-- A dense Gδ set for one original K family, retaining the actual
geometric chart and the regularity state at every original native solution.
The geometric certificate is produced from the original packet at each
centre, and is preserved by the same-chart selection theorem. -/
theorem exists_dense_retainedK_nativeRegularAt_withGeometry
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    {input : HamiltonianChord Datum ((Track forward) chordFinish) High}
    {output : HamiltonianChord Datum ((Track forward) chordStart) High} :
    let Pheight := originalHeightData hRef Up hUp axes (∅,false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C+1)
    let jlo := lowerEmbedding G φ edge Pheight σ₀
    let jhi := upperEmbedding edge hR s
    ∃ Good : Set HilbertParameters, Dense Good ∧ IsGδ Good ∧
      ∀ a ∈ Good, ∀ u : ContinuationStrip (K.family.data a)
        (Track forward) (fun _ ↦ High) input.val output.val,
        ∃ C : RetainedNativeChart (Z := Jet) K.family δ (Track forward) (fun _ ↦ High)
          (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := axes)
            hRef Up hUp WB forward)
          (regularityMovingUpperBrane (edge := edge) WB s forward) input.val output.val,
          RetainedNativeMovingGeometry WB forward jlo jhi LowerFibre C.centre.map C ∧
            RetainedNativeRegularAt C (a,u.map) := by
  intro Pheight σ₀ jlo jhi
  apply exists_dense_nativeRegularAt_retainingCertificate
    (fun C ↦ RetainedNativeMovingGeometry WB forward jlo jhi LowerFibre C.centre.map C)
  intro a u
  obtain ⟨C,hParameter,hMap,hGeometry⟩ :=
    selectedMoving_retainedRegularChart_of_originalPacketWeight_withGeometry
      hQ W s p b ordinaryAxes H aL hPacket he K a u
  refine ⟨C,hParameter,hMap,?_⟩
  rw [hMap]
  exact hGeometry

/-- The full original carriers of both K families have dense Gδ regular
parameter sets whose represented native derivatives satisfy the paper's
relative formula. All geometric and local same-index inputs are discharged
by actual producers and the fixed-chart selection; the result retains the
same charts, represented states and whole native maps used in the formula. -/
theorem exists_retainedK_nativeRegularSets_withRelativeIndex
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    {input : HamiltonianChord Datum ((Track forward) chordFinish) High}
    {output : HamiltonianChord Datum ((Track forward) chordStart) High} :
    let Pheight := originalHeightData hRef Up hUp axes (∅,false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C+1)
    let jlo := lowerEmbedding G φ edge Pheight σ₀
    let jhi := upperEmbedding edge hR s
    ∃ Good : Bool → Set HilbertParameters,
      (∀ i, Dense (Good i) ∧ IsGδ (Good i)) ∧
      ∀ a : Bool → HilbertParameters, (∀ i, a i ∈ Good i) →
        ∀ u : ∀ i, ContinuationStrip ((K i).family.data (a i))
          (Track forward) (fun _ ↦ High) input.val output.val,
        let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
          actualCollaredClosedDifference WB (continuous_movingBoundaryClock forward)
            (continuous_movingBoundaryClock forward) (u false) (u true) LowerFibre High
            (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
        ∃ C : ∀ i, RetainedNativeChart (Z := Jet) (K i).family δ (Track forward) (fun _ ↦ High)
          (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := axes)
            hRef Up hUp WB forward)
          (regularityMovingUpperBrane (edge := edge) WB s forward) input.val output.val,
        ∃ x : ∀ i, StripW1p δ (C i).planes 4,
          (∀ i, RetainedNativeMovingGeometry WB forward jlo jhi LowerFibre (C i).centre.map (C i) ∧
            (x i,a i) ∈ (C i).stateDomain ∧ x i ∈ (C i).tube.core ∧
            (C i).tube.map (x i) = (u i).map ∧ (C i).sectionMap (x i,a i) = 0 ∧
            (fderiv ℝ (fun y ↦ (C i).sectionMap (y,a i)) (x i)).IsFredholm ∧
            (fderiv ℝ (fun y ↦ (C i).sectionMap (y,a i)) (x i)).index =
              (C i).stateLinearization.index ∧
            Surjective (fderiv ℝ (fun y ↦ (C i).sectionMap (y,a i)) (x i))) ∧
          (fderiv ℝ (fun y ↦ (C false).sectionMap (y,a false)) (x false)).index -
            (fderiv ℝ (fun y ↦ (C true).sectionMap (y,a true)) (x true)).index =
              (Native).maslov BOrig := by
  intro Pheight σ₀ jlo jhi
  choose Good hDense hGδ hGood using fun i ↦
    exists_dense_retainedK_nativeRegularAt_withGeometry hQ W s p b
      ordinaryAxes H aL hPacket he (K i) (input := input) (output := output)
  refine ⟨Good,fun i ↦ ⟨hDense i,hGδ i⟩,?_⟩
  intro a ha u BOrig
  choose C hGeometry hRegular using fun i ↦ hGood i (a i) (ha i) (u i)
  obtain ⟨x,hState,hIndex⟩ :=
    exists_retainedK_originalNativeRelativeIndex_of_regularAt hQ W s p b
      ordinaryAxes H aL hPacket he K C a u hRegular hGeometry
  exact ⟨C,x,fun i ↦ ⟨hGeometry i,hState i⟩,hIndex⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_dense_retainedK_nativeRegularAt_withGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_dense_retainedK_nativeRegularAt_withGeometry

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_nativeRegularSets_withRelativeIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedK_nativeRegularSets_withRelativeIndex

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
