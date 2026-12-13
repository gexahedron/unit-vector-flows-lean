module
public import JainFirst.Unconditional.FixedContinuationInverse.MovingMember
public import JainFirst.Unconditional.FixedContinuationInverse.MovingSpectrum
public import JainFirst.Unconditional.FixedContinuationInverse.MovingCollar
public import JainFirst.Unconditional.FixedContinuationInverse.Level
public import JainFirst.Unconditional.FixedContinuationInverse.MovingOrbit
public import JainFirst.Unconditional.FixedContinuationInverse.Moving
public import JainFirst.Pairwise.NativeSelectedMovingEndpointBranes
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry

public import JainFirst.Unconditional.MovingEndInverse.OrbitData
public import JainFirst.Pairwise.NativeSelectedCylindricalDirectionalWitness
public import JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption
import all JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight
public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Unconditional.MovingEndFrames.Negative
public import JainFirst.Unconditional.MovingEndFrames.Positive
public import JainFirst.Unconditional.MovingEndFrames.Traces
public import JainFirst.Unconditional.MovingEndFrames.Readout
public import JainFirst.Unconditional.MovingEndFrames.Increment
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

/-! Use the selected member and the actual negative orbit on their original frames. -/


@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology MeasureTheory Metric
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 14500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option Elab.async false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance fixedCylNegativeMovingTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance fixedCylNegativeMovingTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)
open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "S₀" => Floer.closedStrip
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)
local notation "High" => (upperBrane edge hR s).support
local notation "Chord" d:max => HamiltonianChord Datum (Track d chordStart) High
local notation "Low" d:max T:max => lowerTrack G edge hRef Up hUp WB a d T
local notation "Lo" d:max => lowerEmbedding G φ edge P₀ (profile_smooth WB d 0 chordStart)
local notation "Hi" => upperEmbedding edge hR s
local notation "mid" => stripTransportMidpoint

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (bplus : HilbertParameters) (δ : ℝ)

open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker


open JainFirst.Native.StripAnalysis JainFirst.NativeInterface
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open NativeSelectedContinuationReadoutDraft NativeSelectedContinuationReadoutDraft.BreakingNeck
open scoped ENNReal
local instance fixedCylNegativeMovingLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Feature" => ReferenceFeature RD
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "JLo" d:max => (cobordismFixedBoundary_embeddingBrane (Lo d))
local notation "JHi" => (cobordismFixedBoundary_embeddingBrane Hi)
local notation "LBr" d:max t:max => (fun q : ChordInterval ↦
  (JLo d).continuationGaugeImage
    ((relativeContinuationTubeGauge WB d 0 t).action (q,chordStart)))
local notation "HBr" d:max t:max => (fun q : ChordInterval ↦
  (JHi).continuationGaugeImage
    ((relativeContinuationTubeGauge WB d 0 t).action (q,chordFinish)))
local notation "symp" => SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic RD)

open JainFirst.Unconditional.CylindricalRegularity.Aligned
open JainFirst.Unconditional.CrossBlock
open JainFirst.Pairwise.NativeSelectedCylindricalDirectionalWitness
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
open JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData

open JainFirst.Pairwise.NativeSelectedMovingEndpointBranes
  JainFirst.Unconditional.ContinuationActualIndexAttachment
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationPhysicalPhase

local notation "endTime" j:max => (if j then chordFinish else chordStart)
local notation "atChord" d:max j:max => HamiltonianChord Datum (Track d (endTime j)) High
local notation "smoothAt" d:max j:max => contDiff_movingProfile_at_boundary WB d (endTime j)
local notation "embAt" d:max j:max => lowerEmbedding G φ edge P₀ (smoothAt d j)
local notation "loAt" d:max j:max => (cobordismFixedBoundary_embeddingBrane (embAt d j))
local notation "trackLo" d:max => regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge)
  (a := a) hRef Up hUp WB d
local notation "trackHi" d:max => regularityMovingUpperBrane (edge := edge) WB s d
local notation "loRangeAt" d:max j:max => lowerEmbedding_range G φ edge P₀ (smoothAt d j)
local notation "hiRangeAt" => upperEmbedding_range edge hR s
local notation "selAt" d:max j:max => RetainedMemberSelection hQ W (smoothAt d j) p s b
local notation "autIdxAt" d:max j:max sel:max v:max => JainFirst.Unconditional.CrossBlock.levelIndex RD
  (embAt d j) Hi (loRangeAt d j) hiRangeAt sel v

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

local notation "asLevel" u:max => upperStrip (upperBrane_support edge hR s) u
local notation "Wt" => Kplus.family.data bplus
local notation "Memb" i:max o:max => ContinuationStrip Wt (Track forward)
  (fun _ ↦ High) (Subtype.val i) (Subtype.val o)

local instance fixedNegativeMovingBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

theorem fixed_negative_moving
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) (hδ : 0 < δ)
    {r η : ℝ} (sel : (selAt forward false) r η)
    (i : atChord forward true) (o : atChord forward false)
    (z : atChord forward false) (w : Memb i o) (u : Strip Datum o z)
    (hw : MovingAtIndex hQ W s p b Kplus δ bplus i o w 0)
    (hRegular : RetainedLevelRegular hQ W (smoothAt forward false) p s b sel δ (asLevel u))
    (hn : (asLevel u).Nonstationary)
    (hOne : autIdxAt forward false sel (asLevel u) = 1)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : ChordFlowCoordinates Datum (Track forward (endTime false)) High o.val X}
    {T : NegativeMovingFrames WB forward (trackLo forward) (trackHi forward) δ C w u}
    (F : NegativeMovingPhase T)
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ.le) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      InverseAt (T := T.toBreakingFrameFamily) (side := false)
        (F.toOriginalPhysicalPhaseSlice hδ.le hNatural hNative) B R := by
  let _ : (loAt forward false).model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : (JHi).model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  have hL := lowerBrane_isLagrangian G φ edge P₀ (smoothAt forward false)
  have hU := upperBrane_isLagrangian edge hR s
  obtain ⟨gap,hGap,hSpec⟩ := fixed_spectrum hQ W s p b δ ordinaryAxes H aL hPacket he
    forward false o
  obtain ⟨hj,Cw,hCw⟩ := fixed_moving_member hQ W s p b Kplus bplus δ
    ordinaryAxes H aL hPacket hδ he i o w hw
  have hu := fixed_at_jets hQ W s p b Kplus δ ordinaryAxes H aL hPacket he false u
  have ho := moving_orbit_at hQ W s p b δ ordinaryAxes H aL hPacket he hδ.le
    forward false sel u hRegular hn hOne
  exact F.fixed_inverse hδ.le hNatural hNative symp (loAt forward false) JHi
    hL hU (moving_support_at hQ W forward false) rfl hGap.2 hSpec
    (retainedData_hamiltonian_zero hQ W s p b)
    (moving_collar_at hQ W s p b Kplus bplus false) hj hu Cw hCw ho

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
