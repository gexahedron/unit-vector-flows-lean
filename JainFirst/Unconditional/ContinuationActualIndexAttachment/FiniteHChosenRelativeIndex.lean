module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHChosenIndex

/-!
# Relative index of the actual chosen sections for the moving homotopy

The two choices P are supplied before the comparison. The auxiliary
charts are used solely to compute their indices. The reference strip
may be at a different neck with the same full paths.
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
local instance finiteHChosenRelativeIndexTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finiteHChosenRelativeIndexTraceSmooth : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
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
private local instance c2framedMovingFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance

private local instance c2framedMovingFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
private local instance c2framedMovingFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
private local instance c2framedMovingFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
private local instance c2framedMovingFeatureJetNormedSpace : NormedSpace ℝ FeatureJet := Prod.normedSpace
private local instance c2framedMovingFeatureJetProper : ProperSpace FeatureJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ FeatureJet
local notation "PHeight" => originalHeightData hRef Up hUp axes (∅, false)
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

private local instance c2retainedMovingFeatureDimension : FiniteDimensional ℝ (ReferenceFeature RD) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance

private local instance c2framedMovingFeatureDimension : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  unfold CobordismFixedBoundaryFeatures
  infer_instance

/-- Relative Maslov formula for the very state derivatives used by
the retained joint sections, including the zero-neck face. -/
theorem finiteH_chosen_relative_index
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (Hbase : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes Hbase aL δ)
    (hδ : 0 < δ) (he : edge ∉ s) {forward : Bool}
    (Kfirst : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : Bool → HilbertParameters)
    (T : Bool → ℝ) (hT : ∀ i, 0 ≤ T i)
    (c : Bool → HilbertParameters × HilbertParameters)
    {input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) High}
    (u : ∀ i, ContinuationStrip
      (translatedData (Kfirst i).family (Ksecond i).family (bfirst i) (bsecond i) (T i) (c i))
      (Track forward (T i)) (fun _ ↦ High) input.val output.val)
    (P : ∀ i, NativeSectionChosen hQ W s p b (Kfirst i) (Ksecond i)
      (bfirst i) (bsecond i) (T i,c i) (u i) δ) :
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference WB (continuous_compactClock forward (T false))
        (continuous_compactClock forward (T true)) (u false) (u true) LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by rw [compactClock_chordStart,compactClock_chordStart])
        (by rw [compactClock_chordFinish,compactClock_chordFinish])
    (fderiv ℝ (fun x : StripW1p δ (P false).reference.planes 4 ↦
      (P false).sectionMap (x,(T false,c false))) 0).index -
    (fderiv ℝ (fun x : StripW1p δ (P true).reference.planes 4 ↦
      (P true).sectionMap (x,(T true,c true))) 0).index = (Native).maslov BOrig := by
  intro BOrig
  obtain ⟨planes,S,Ψ,C,Gcoef,Fcoef,hG,hF,hPhysical,hNative,_hOriginal,h₀,h₁,hIndex,_⟩ :=
    exists_finiteH_originalJointRelativeIndex_of_originalPacketWeight hQ W s p b
      ordinaryAxes Hbase aL hPacket he Kfirst Ksecond bfirst bsecond T hT c u
  let L (i : Bool) : StripW1p δ (planes i) 4 →L[ℝ] StripLp (E := Fibre) 4 :=
    (S i).spatialLinearization (C i).background (C i).backgroundDomain
      (C i).backgroundDomain_open
      (fun x ↦ Gcoef i ((T i,c i),x)) (fun x ↦ Fcoef i ((T i,c i),x))
      (contDiffOn_coeff_freeze (T i,c i) (hG i))
      (contDiffOn_coeff_freeze (T i,c i) (hF i))
  have hind (i : Bool) :
      (fderiv ℝ (fun x : StripW1p δ (P i).reference.planes 4 ↦
        (P i).sectionMap (x,(T i,c i))) 0).index = (L i).index := by
    have hL : IsPhysicalState (relativeMovingTube WB forward (S i) (T i) (T i))
        (translatedData (Kfirst i).family (Ksecond i).family (bfirst i) (bsecond i) (T i) (c i))
        (L i) :=
      moving_stateDerivative_native WB forward (Kfirst i).family (Ksecond i).family
        (bfirst i) (bsecond i) (S i) (T i,c i) (u i) (hPhysical i).1
        (C i).background (C i).backgroundDomain (C i).backgroundDomain_open
        (Gcoef i) (Fcoef i) (hG i) (hF i) (C i).background_mem
        (hNative i).1 (hNative i).2.1
    have hf : (L i).IsFredholm := by cases i <;> assumption
    exact finiteH_chosen_state_index hQ W s p b (Kfirst i) (Ksecond i)
      (bfirst i) (bsecond i) (T i,c i) (u i) (S i) (hPhysical i).1
      ((hPhysical i).2.2.2.1 0 (S i).zero_mem_core)
      ((hPhysical i).2.2.2.2.1 0 (S i).zero_mem_core) hδ.le (C i) hL hf (P i)
  rw [hind false,hind true]
  exact hIndex

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
