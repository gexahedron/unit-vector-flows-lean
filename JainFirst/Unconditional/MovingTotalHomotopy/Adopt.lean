module
public import JainFirst.Unconditional.MovingTotalHomotopy.Near
public import JainFirst.Unconditional.MovingTotalHomotopy.Fibre

public import JainFirst.Unconditional.MovingEndInverse.RegularZero
public import JainFirst.Unconditional.RelativeParameterRegularity.Residual
public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Unconditional.MovingEndFrames.Negative
public import JainFirst.Unconditional.MovingEndFrames.Positive
public import JainFirst.Unconditional.MovingEndFrames.Traces
public import JainFirst.Unconditional.MovingEndFrames.Readout
public import JainFirst.Unconditional.MovingEndFrames.Increment
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

/-! On the same native neighbourhood the joint index is the full state index plus one. -/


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

local instance movingTotalAdoptTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingTotalAdoptTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (T₀ δ : ℝ) (c : HilbertParameters × HilbertParameters)

local notation "Data" T:max => translatedData Kplus.family Kminus.family bplus bminus T c
local notation "Moving" i:max o:max => ContinuationStrip (Data T₀) (Low forward T₀)
  (fun _ ↦ High) (i).val (o).val
local notation "Retained" => EndFamilyAt WB forward (Lo forward) Hi K₀ T₀ δ
  Kplus.family Kminus.family bplus bminus c


open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker


open JainFirst.Native.StripAnalysis JainFirst.NativeInterface
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open NativeSelectedContinuationReadoutDraft NativeSelectedContinuationReadoutDraft.BreakingNeck
open scoped ENNReal
local instance movingTotalAdoptLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

open JainFirst.Unconditional.RelativeContinuationFredholm
open JainFirst.Unconditional.RelativeHomotopyChartCover
open JainFirst.Pairwise.NativeRelativeContinuationUniversal
open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
open JainFirst.Unconditional.RelativeParameterRegularity

local notation "Fam" => (fun r : Parameter ↦
  translatedData Kplus.family Kminus.family bplus bminus (Prod.fst r) (Prod.snd r))
local notation "Lower" => (fun r : Parameter ↦ Low forward (Prod.fst r))
local notation "Upper" => (fun (_ : Parameter) (_ : ChordInterval) ↦ High)
local notation "Points" i:max o:max => NativeCarrier Fam Lower Upper (Subtype.val i) (Subtype.val o)
local notation "atPoint" i:max o:max => nativePoint Fam Lower Upper (Subtype.val i) (Subtype.val o)
local notation "SectionAt" => NativeSectionChosen hQ W s p b Kplus Kminus bplus bminus


open JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
open TopologicalSpace

local notation "solAt" t:max i:max o:max => ContinuationStrip (Data t) (Low forward t)
  (fun _ ↦ High) (Subtype.val i) (Subtype.val o)
local notation "FibreAt" i:max o:max => NativeAt (nativeParameter Fam Lower Upper (Subtype.val i) (Subtype.val o)) c
local notation "readTime" z:max => Prod.fst (Prod.fst (Subtype.val (Subtype.val z)))
local notation "readMap" z:max => Prod.snd (Subtype.val (Subtype.val z))

local notation "frozen" i:max o:max => frozenPoint hQ W s p b Kplus Kminus bplus bminus c i o
local notation "zerosAt" i:max o:max => zeroLocus hQ W s p b Kplus Kminus bplus bminus δ c i o
local notation "posZeros" i:max o:max => positiveZeroLocus hQ W s p b Kplus Kminus bplus bminus δ c i o

theorem nearby_state_zero
    (S : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W S s b)
    (hIncoming : forward = false → edge ∉ s) (hδ : 0 < δ)
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ)
    {i o : Chord forward}
    {r : Parameter} {v : ContinuationStrip (Fam r) (Lower r) (Upper r) i.val o.val}
    (P : SectionAt r v δ)
    {N : Set (StripW1p δ P.reference.planes 4 × Parameter)}
    (hN : N ⊆ P.reference.tube.region ×ˢ movingNeckNeighborhood r.1)
    (C : OriginalZeroChart (nativeTime Fam Lower Upper i.val o.val)
      (nativeParameter Fam Lower Upper i.val o.val)
      (nativeMap Fam Lower Upper i.val o.val) P.sectionMap
      (fun x ↦ (relativeMovingTube WB forward P.reference.tube r.1 x.2.1).map x.1) N)
    (z : FibreAt i o)
    (q : {x // x ∈ N ∧ P.sectionMap x = 0}) (hq : (C.zeroHomeomorph q).val = z.val)
    (hi : (fderiv ℝ (fixedEquation P.sectionMap c) (q.val.1,q.val.2.1)).index = 1) :
    z ∈ (zerosAt i o) := by
  obtain ⟨t,w,rfl⟩ := point_of_frozen hQ W s p b Kplus Kminus bplus bminus c z
  have ht := C.time_readout q
  have hm := C.map_readout q
  rw [hq] at ht hm
  change t = q.val.2.1 at ht
  change w.map = (relativeMovingTube WB forward P.reference.tube r.1 q.val.2.1).map q.val.1 at hm
  have hx := (hN q.property.1).1
  have ht' : t ∈ Ioo (r.1-1) (r.1+1) := by
    rw [ht]
    exact (hN q.property.1).2
  rw [← ht] at hm hi
  let Q' := select_retainedStageSection hQ W s p b Kplus Kminus bplus bminus (t,c) w
    S hStage hIncoming hδ.le outgoing incoming
  have hEnd := movingRelativeContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kplus Kminus bplus bminus t c w
  have hD := (adopted_index hQ W s p b Kplus Kminus bplus bminus t δ c hδ.le
    w Q' P q.val.1 hx ht' hm.symm hEnd).2.1
  change (fderiv ℝ (fixedEquation P.sectionMap c) (q.val.1,t)).index =
    Q'.stateDerivative.index + 1 at hD
  exact ⟨t,w,Q',by omega,rfl⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
