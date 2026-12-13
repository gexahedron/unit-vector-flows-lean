module

public import JainFirst.Unconditional.MovingEndInverse.OrbitData
public import JainFirst.Unconditional.MovingEndInverse.MemberData
public import JainFirst.Unconditional.MovingEndInverse.Family
public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Unconditional.MovingEndFrames.Negative
public import JainFirst.Unconditional.MovingEndFrames.Positive
public import JainFirst.Unconditional.MovingEndFrames.Traces
public import JainFirst.Unconditional.MovingEndFrames.Readout
public import JainFirst.Unconditional.MovingEndFrames.Increment
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

/-! Local estimate for any one of the retained end families with its own equation. -/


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

local instance movingEndInvRetainedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingEndInvRetainedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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
local instance movingEndInvRetainedLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
open JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData

local notation "endLoc" u:max => StripLocation incl Base δ (Strip.toContinuation u)
  (fun _ ↦ JLo forward) (fun _ ↦ JHi)
local notation "pEst" => EndFamilyAt.estimate WB forward (Lo forward) Hi K₀ T₀ δ Kplus.family Kminus.family bplus bminus c

theorem retained_joint
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s)
    (hδ : 0 ≤ δ) (side : Bool)
    {i o : Chord forward} (w : Moving i o)
    (hw : HasMovingModel hQ W s p b Kplus Kminus bplus bminus T₀ δ c w)
    (g : Chord forward) {x y : Chord forward} (u : Strip Datum x y)
    (hu : HasOrbitModel hQ W s p b δ hδ forward side u (JLo forward))
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (C : ChordFlowCoordinates Datum (Track forward chordStart) High g.val Z)
    {D₀ D₁ : ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD)}
    {i' o' : C(ChordInterval,Target)} {A₀ A₁ B₀ B₁ : ChordInterval → Set Target}
    (l : ContinuationStrip D₀ A₀ A₁ g.val o')
    (r : ContinuationStrip D₁ B₀ B₁ i' g.val)
    (hl : ContinuationStripFullEndJets l δ) (hr : ContinuationStripFullEndJets r δ)
    (ha : l.map = if side then w.map else u.map)
    (hb : r.map = if side then u.map else w.map)
    {U' : ℝ → C(Square,Target)} {q : ℝ → ℝ}
    (X : Retained l.map r.map U' q)
    (hEnds : ∀ᶠ R in atTop, ∀ t,
      U' R (chordStart,t) = o' t ∧ U' R (chordFinish,t) = i' t)
    (hsp : spliced side C l.map r.map (fun R ↦ U' (2*R))) :
    ∃ (V' : endLoc u) (J₀ : InteriorPhaseTest Fibre), unit_response u (V'.tube.frame V'.state) J₀ ∧
      ∃ k > (0 : ℝ), ∀ᶠ R in atTop, pEst X (V'.tube.frame V'.state) J₀ side k R := by
  obtain ⟨M,f,hF,hj⟩ := hw
  obtain ⟨V',J₀,hn,hrec⟩ := hu
  obtain ⟨gap,hgap,hSpec⟩ := breaking_spectrum hQ W s p b δ ordinaryAxes H aL hPacket he forward g
  have h₀ := retainedData_hamiltonian_zero hQ W s p b
  have hj₀ := actual_lower hQ W forward
  have ht := stable_at WB forward (Lo forward) Hi K₀ T₀ Kplus.family Kminus.family
    bplus bminus c hj₀ h₀
  have : (JLo forward).model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : (JHi).model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  have hL := lowerBrane_isLagrangian G φ edge P₀ (profile_smooth WB forward 0 chordStart)
  have hU := upperBrane_isLagrangian edge hR s
  refine ⟨V',J₀,hn,?_⟩
  exact EndFamilyAt.large WB forward (Lo forward) Hi K₀ T₀ δ Kplus.family Kminus.family bplus bminus c
    hj₀ hδ side w M f hF (symp) g (JLo forward) JHi hL hU (actual_support hQ W forward)
    rfl hgap.2 hSpec ht h₀ u V' J₀ hrec hj C l r hl hr ha hb X hEnds hsp

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
