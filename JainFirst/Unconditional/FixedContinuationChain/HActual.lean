module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHChosenRelativeIndex
public import JainFirst.Unconditional.FixedContinuationChain.HPiece
public import JainFirst.Unconditional.FixedContinuationChain.Represents

/-! Compute the same signed end terms for the chosen state block at a finite neck, including the identity equation used for autonomous pieces. -/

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

local instance chainHInst1 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance chainHInst2 : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance chainHInst3 : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance chainHInst4 : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance chainHInst5 : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance chainHInst6 : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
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
private local instance chainHframedMovingFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance

private local instance chainHframedMovingFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
private local instance chainHframedMovingFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
private local instance chainHframedMovingFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
private local instance chainHframedMovingFeatureJetNormedSpace : NormedSpace ℝ FeatureJet := Prod.normedSpace
private local instance chainHframedMovingFeatureJetProper : ProperSpace FeatureJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ FeatureJet
local notation "PHeight" => originalHeightData hRef Up hUp axes (∅, false)
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption

private local instance chainHretainedMovingFeatureDimension : FiniteDimensional ℝ (ReferenceFeature RD) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  unfold ReferenceFeature CobordismFixedBoundaryFeatures
  infer_instance

private local instance chainHframedMovingFeatureDimension : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  unfold CobordismFixedBoundaryFeatures
  infer_instance

open JainFirst.Unconditional.ContinuationRemovable
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16

local notation "hW" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (NativeCylindricalTestWindow.C WB + 1)
local notation "Lo" => cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge PHeight hW)
local notation "Hi" => cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)
local notation "Clock" d:max => if d then (0 : ℝ) else 1


theorem moving_chosen_piece
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (Hbase : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes Hbase aL δ)
    (hδ : 0 < δ) (he : edge ∉ s) {forward : Bool}
    (Kfirst : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (Ksecond : Family G φ edge hRef Up hUp hR WB s axes Datum (!forward))
    (bfirst bsecond : HilbertParameters)
    (T : ℝ) (hT : 0 ≤ T)
    (c : HilbertParameters × HilbertParameters)
    {input output : HamiltonianChord Datum
      (movingLowerTrack G edge hRef Up hUp WB axes forward chordStart) High}
    (u : ContinuationStrip
      (translatedData Kfirst.family Ksecond.family bfirst bsecond T c)
      (Track forward T) (fun _ ↦ High) input.val output.val)
    (P : NativeSectionChosen hQ W s p b Kfirst Ksecond
      bfirst bsecond (T,c) u δ)
    (cost : (ℝ × (ChordInterval → Target)) → ℝ) (hc : CommonCost WB Lo Hi cost) :
    Piece.Represents WB (Native) cost
      (Clock forward,fun t ↦ output.val t) (Clock forward,fun t ↦ input.val t)
      (actualCollaredClass WB (continuous_compactClock forward T) u LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl))
      (fderiv ℝ (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(T,c))) 0).index := by
  let Pheight := originalHeightData hRef Up hUp axes (∅,false)
  let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
    contDiff_cylindricalTestProfile (WB).H ((WB).C+1)
  let jlo := lowerEmbedding G φ edge Pheight σ₀
  let jhi := upperEmbedding edge hR s
  obtain ⟨cClock,_,F,hRotation,hvlo,hvhi,Raw,Ψ,J,M,hMap,_,_,_,hTrace₀,hTrace₁,hSmooth,
    _,_,_,⟨A⟩,hNorm,hResidual,⟨C⟩⟩ :=
    exists_finiteH_originalPacket_localStateChart_withJointReadout hQ W s p b
      ordinaryAxes Hbase aL hPacket he Kfirst Ksecond bfirst bsecond hT c u
  let v := finiteHTaperedCenter WB forward T u.map
  let planes := cobordismFixedBoundaryTracePlanes jlo jhi v F.frame hvlo hvhi
  let S := Raw.postcomposeContinuationGauge
    (finiteHAbsoluteTubeGauge (D := RD) WB forward T (finiteHTaperedClock forward T) (fun _ ↦ rfl))
  let D₀ := translatedData Kfirst.family Ksecond.family
    bfirst bsecond T c
  let hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  let Qend (d side : Bool) : Submodule ℝ Fibre := if side = true then
    (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) Model jhi (hvhi (face d)).choose).range.comap
      (F.frame (face d,chordFinish)).toContinuousLinearMap.toLinearMap
    else (mfderiv ((𝓘(ℝ)).prod (nativeVertexModel V)) Model jlo (hvlo (face d)).choose).range.comap
      (F.frame (face d,chordStart)).toContinuousLinearMap.toLinearMap
  let gain (d : Bool) := compactClock forward T (face d) *
    selectedPlanarProfileDerivative WB
      (planarGaugeMotion WB (-compactClock forward T (face d))
        (u.map (face d,chordStart))).1.1
  have hStat (d : Bool) (t : ChordInterval) :
      u.map (face d,t) = u.map (face d,chordStart) := by
    cases d
    · exact (u.atOutput t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian Datum
          (retainedData_hamiltonian_zero hQ W s p b) output t).trans (u.atOutput chordStart).symm)
    · exact (u.atInput t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian Datum
          (retainedData_hamiltonian_zero hQ W s p b) input t).trans (u.atInput chordStart).symm)
  obtain ⟨Gcoef,Fcoef,hG,hF,hGnative,hFnative,_,_,_,hLinearization⟩ :=
    exists_finiteH_jointSection_of_retainedPhysicalReadout WB forward S hω
      Kfirst.family Ksecond.family bfirst bsecond (T,c) u hMap C Ψ hSmooth hResidual
  let L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
    S.spatialLinearization C.background C.backgroundDomain
      C.backgroundDomain_open
      (fun x ↦ Gcoef ((T,c),x)) (fun x ↦ Fcoef ((T,c),x))
      (contDiffOn_coeff_freeze (T,c) hG)
      (contDiffOn_coeff_freeze (T,c) hF)
  have hL : IsPhysicalState (relativeMovingTube WB forward S T T) D₀ L :=
    moving_stateDerivative_native WB forward Kfirst.family Ksecond.family
      bfirst bsecond S (T,c) u hMap C.background C.backgroundDomain C.backgroundDomain_open
      Gcoef Fcoef hG hF C.background_mem hGnative hFnative
  have heq : L = fderiv ℝ Ψ 0 := hLinearization
  have hFred : L.IsFredholm := by rw [heq]; exact A.fredholm
  have hi := finiteH_chosen_state_index hQ W s p b Kfirst Ksecond bfirst bsecond (T,c) u
    S hMap (hTrace₀ 0 S.zero_mem_core) (hTrace₁ 0 S.zero_mem_core) hδ.le C hL hFred P
  rw [hi,heq]
  let q := Piece.ofPhysical WB (continuous_compactClock forward T) u LowerFibre High
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨q,Prod.ext (compactClock_chordStart forward T) (funext u.atOutput),
    Prod.ext (compactClock_chordFinish forward T) (funext u.atInput),
    Piece.physical_class WB (continuous_compactClock forward T) u LowerFibre High
      (fun _ ↦ rfl) (fun _ ↦ rfl),?_⟩
  refine finiteH_indexed_piece WB forward T Lo Hi cost hc jlo jhi (Native)
    (originalCollaredNativeSections_lower G φ edge hRef Up hUp hR WB axes s)
    (originalCollaredNativeSections_upper G φ edge hRef Up hUp hR WB axes s)
    q rfl F hRotation hStat hω hvlo hvhi planes rfl δ Qend (J (mid,mid)) _ A ?_
  intro d side w
  have hSide (η : ChordInterval) (hη : compactClock forward T η = movingBoundaryClock forward chordStart) :
      shifted WB Lo Hi (compactClock forward T η,fun t ↦ u.map (η,t)) side =
        if side = true then upperBrane edge hR s else
          lowerBrane G φ edge Pheight (contDiff_movingProfile_at_boundary WB forward chordStart) := by
    unfold shifted
    rw [hη]
    cases side
    · exact gaugeImage_outgoingLower_eq_movingLower G φ edge Pheight WB forward σ₀ chordStart
    · exact gaugeImage_upper_eq_upper edge WB forward s chordStart
  have hη : compactClock forward T (face d) = movingBoundaryClock forward chordStart := by
    cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true, compactClock_chordStart,
      compactClock_chordFinish,movingBoundaryClock_chordStart]
  change w ∈ continuationIndexNormalizedEndPlanes Qend gain d side ↔
    (shifted WB Lo Hi (compactClock forward T (face d),fun t ↦ u.map (face d,t)) side).TangentAt
      (u.map (face d,chordStart))
      (finiteHPhysicalVerticalFrame WB forward T u.map F (face d,chordStart) w)
  rw [hSide _ hη]
  exact hNorm d side w

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
