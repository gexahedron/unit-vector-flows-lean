module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeSelection

/-! Keep the actual index geometry through selection on every original K
endpoint fibre. The original complete chord carriers are already finite,
so the same residual-parameter argument now retains the exact chart and
represented operator needed for the paper's relative Maslov formula. -/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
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

local instance nativeAllChordsFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance nativeAllChordsFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance nativeAllChordsFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance nativeAllChordsFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance nativeAllChordsFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance nativeAllChordsFeatureJetProper : ProperSpace Jet := by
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

/-- Full original native regularity with the chart geometry retained.
Every complete ordered endpoint pair and every original solution is
covered; the same chart owns its geometry, physical state and derivative. -/
def SelectedMovingFamilyRegularWithGeometry {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (δ : ℝ) (a : HilbertParameters) : Prop :=
  ∀ (input : HamiltonianChord Datum ((Track forward) chordFinish) High)
    (output : HamiltonianChord Datum ((Track forward) chordStart) High)
    (u : ContinuationStrip (K.family.data a) (Track forward) (fun _ ↦ High) input.val output.val),
    ∃ C : RetainedNativeChart (Z := Jet) K.family δ (Track forward) (fun _ ↦ High)
      (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := axes)
        hRef Up hUp WB forward)
      (regularityMovingUpperBrane (edge := edge) WB s forward) input.val output.val,
      RetainedNativeMovingGeometry WB forward
        (lowerEmbedding G φ edge (originalHeightData hRef Up hUp axes (∅,false))
          (contDiff_cylindricalTestProfile (WB).H ((WB).C+1)))
        (upperEmbedding edge hR s) LowerFibre C.centre.map C ∧
      RetainedNativeRegularAt C (a,u.map)

/-- The strengthened selected property implies the original full-family
regularity property by forgetting only the additional geometric certificate.
It retains the identical native charts, represented states and operators. -/
theorem SelectedMovingFamilyRegularWithGeometry.regular
    {forward : Bool} (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    {δ : ℝ} {a : HilbertParameters}
    (h : SelectedMovingFamilyRegularWithGeometry hQ W s p b K δ a) :
    SelectedMovingFamilyRegular hQ W s p b K δ a := by
  intro input output u
  obtain ⟨C,_hGeometry,hRegular⟩ := h input output u
  exact hRegular.nativeRegularAt

/-- One residual set for every complete endpoint pair of the same original
K family, now retaining its geometric index certificate. Finiteness of the
original chord carriers is proved from the original packet context; no
extra carrier or analytic hypothesis is required. -/
theorem residual_SelectedMovingFamilyRegularWithGeometry
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge hRef Up hUp hR WB s axes Datum forward) :
    ∀ᶠ a in residual HilbertParameters,
      SelectedMovingFamilyRegularWithGeometry hQ W s p b K δ a := by
  let _ : Finite (HamiltonianChord Datum ((Track forward) chordFinish) High) :=
    selectedMoving_input_chords_finite hQ W s p b he forward
  let _ : Finite (HamiltonianChord Datum ((Track forward) chordStart) High) :=
    selectedMoving_output_chords_finite hQ W s p b he forward
  unfold SelectedMovingFamilyRegularWithGeometry
  apply eventually_countable_forall.mpr
  intro input
  apply eventually_countable_forall.mpr
  intro output
  obtain ⟨Good,hDense,hGδ,hGood⟩ :=
    exists_dense_retainedK_nativeRegularAt_withGeometry hQ W s p b
      ordinaryAxes H aL hPacket he K (input := input) (output := output)
  filter_upwards [residual_of_dense_Gδ hGδ hDense] with a ha
  exact hGood a ha

/-- For a residual set of the original Hilbert parameters, every original
endpoint fibre of both K families carries the relative formula on its
actual represented native derivatives. No chart-geometry, same-index,
analytic-loop or Maslov-equality premise is supplied. -/
theorem residual_retainedK_allChords_withRelativeIndex
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum forward) :
    let Pheight := originalHeightData hRef Up hUp axes (∅,false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C+1)
    let jlo := lowerEmbedding G φ edge Pheight σ₀
    let jhi := upperEmbedding edge hR s
    ∀ᶠ a in residual HilbertParameters,
      ∀ (input : HamiltonianChord Datum ((Track forward) chordFinish) High)
        (output : HamiltonianChord Datum ((Track forward) chordStart) High)
        (u : ∀ i, ContinuationStrip ((K i).family.data a)
          (Track forward) (fun _ ↦ High) input.val output.val),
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
            (x i,a) ∈ (C i).stateDomain ∧ x i ∈ (C i).tube.core ∧
            (C i).tube.map (x i) = (u i).map ∧ (C i).sectionMap (x i,a) = 0 ∧
            (fderiv ℝ (fun y ↦ (C i).sectionMap (y,a)) (x i)).IsFredholm ∧
            (fderiv ℝ (fun y ↦ (C i).sectionMap (y,a)) (x i)).index =
              (C i).stateLinearization.index ∧
            Surjective (fderiv ℝ (fun y ↦ (C i).sectionMap (y,a)) (x i))) ∧
          (fderiv ℝ (fun y ↦ (C false).sectionMap (y,a)) (x false)).index -
            (fderiv ℝ (fun y ↦ (C true).sectionMap (y,a)) (x true)).index =
              (Native).maslov BOrig := by
  intro Pheight σ₀ jlo jhi
  filter_upwards [residual_SelectedMovingFamilyRegularWithGeometry hQ W s p b
      ordinaryAxes H aL hPacket he (K false),
    residual_SelectedMovingFamilyRegularWithGeometry hQ W s p b
      ordinaryAxes H aL hPacket he (K true)] with a hFalse hTrue
  intro input output u BOrig
  have hRegular (i : Bool) :
      SelectedMovingFamilyRegularWithGeometry hQ W s p b (K i) δ a := by
    cases i
    · exact hFalse
    · exact hTrue
  choose C hGeometry hStates using fun i ↦ hRegular i input output (u i)
  obtain ⟨x,hState,hIndex⟩ :=
    exists_retainedK_originalNativeRelativeIndex_of_regularAt hQ W s p b
      ordinaryAxes H aL hPacket he K C (fun _ ↦ a) u hStates hGeometry
  exact ⟨C,x,fun i ↦ ⟨hGeometry i,hState i⟩,hIndex⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.SelectedMovingFamilyRegularWithGeometry.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SelectedMovingFamilyRegularWithGeometry.regular

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.residual_SelectedMovingFamilyRegularWithGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_SelectedMovingFamilyRegularWithGeometry

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.residual_retainedK_allChords_withRelativeIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residual_retainedK_allChords_withRelativeIndex

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
