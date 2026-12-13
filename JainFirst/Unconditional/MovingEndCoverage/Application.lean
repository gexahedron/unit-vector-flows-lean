module

public import JainFirst.Unconditional.MovingEndCoverage.Input
public import JainFirst.Unconditional.MovingEndCoverage.Output

public import JainFirst.Unconditional.MovingEndInverse.Application
public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Unconditional.MovingEndFrames.Negative
public import JainFirst.Unconditional.MovingEndFrames.Positive
public import JainFirst.Unconditional.MovingEndFrames.Traces
public import JainFirst.Unconditional.MovingEndFrames.Readout
public import JainFirst.Unconditional.MovingEndFrames.Increment
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

/-! On both ends and both directions, the same choices work for every approaching sequence. -/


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
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingEndCoversSelectedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingEndCoversSelectedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp axes (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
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
local notation "ClosedBand" => Floer.closedStrip
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)
local notation "High" => (upperBrane edge hR s).support
local notation "Chord" d:max => HamiltonianChord Datum (Track d chordStart) High
local notation "Low" d:max T:max => lowerTrack G edge hRef Up hUp WB axes d T
local notation "Lo" d:max => lowerEmbedding G φ edge P₀ (profile_smooth WB d 0 chordStart)
local notation "Hi" => upperEmbedding edge hR s
local notation "mid" => stripTransportMidpoint

open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker


open JainFirst.Native.StripAnalysis JainFirst.NativeInterface
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open NativeSelectedContinuationReadoutDraft NativeSelectedContinuationReadoutDraft.BreakingNeck
open scoped ENNReal
local instance movingEndCoversSelectedLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
open JainFirst.Pairwise.CobordismFixedBoundarySpatialSectionData

local notation "pSmooth" d:max => profile_smooth WB d 0 chordStart
local notation "emb" d:max => lowerEmbedding G φ edge P₀ (pSmooth d)
local notation "loRange" d:max => lowerEmbedding_range G φ edge P₀ (pSmooth d)
local notation "hiRange" => upperEmbedding_range edge hR s
local notation "orbitSel" d:max => RetainedMemberSelection hQ W (pSmooth d) p s b

open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
local notation "endChr" x:max => zeroNeckChord hQ W s p b x
local notation "autIdx" d:max sel:max v:max => JainFirst.Unconditional.CrossBlock.levelIndex RD
  (emb d) Hi (loRange d) hiRange sel v

open JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
open JainFirst.Pairwise.NativeCylindricalRigid
open JainFirst.Unconditional.CrossBlock.RetainedMember
open JainFirst.Unconditional.CylindricalEndBlocks

local notation "reps" d:max sel:max x:max y:max => indexOneQuotient RD (emb d) Hi
  (loRange d) hiRange sel (endChr x) (endChr y)


variable (K : ∀ d : Bool, Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) d)
    (a : Bool → HilbertParameters) (δ : ℝ) (c : HilbertParameters × HilbertParameters)

local notation "solH" d:max T:max x:max y:max => ContinuationStrip
  (translatedData (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) T c)
  (lowerTrack G edge hRef Up hUp WB axes d T) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)

open JainFirst.Unconditional.MovingEndInverse
open JainFirst.Unconditional.RelativeParameterRegularity
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

local notation "hidx" d:max => AtMovingIndex hQ W s p b K a δ c d
local notation "regK" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
local notation "regH" d:max i:max o:max => MovingFibreRegular hQ W s p b (K d) (K (!d)) (a d) (a (!d))
  (input := i) (output := o)

local notation "negMembers" d:max i:max o:max => Σ t : ℝ, {w : solH d t i o //
  0 < t ∧ (hidx d) t i o w (-1)}

local notation "choices" d:max sel:max => RepresentativeChoice hQ W s p b d sel
local notation "chosen" d:max sel:max => IsRepresentativeChoice hQ W s p b d sel

local notation "outConfig" d:max sel:max => OutputConfigurations hQ W s p b K a δ c d sel
local notation "inConfig" d:max sel:max => InputConfigurations hQ W s p b K a δ c d sel

local notation "wn" j:max => Prod.fst (Sigma.snd (Sigma.snd (Sigma.snd j)))
local notation "neck" j:max => Sigma.fst (wn j)
local notation "member" j:max => Subtype.val (Sigma.snd (wn j))
local notation "quotientAt" j:max => Prod.snd (Sigma.snd (Sigma.snd (Sigma.snd j)))
local notation "inPath" j:max => Sigma.fst j
local notation "outPath" j:max => Sigma.fst (Sigma.snd j)
local notation "extraPath" j:max => Sigma.fst (Sigma.snd (Sigma.snd j))
local notation "outOrbit" v:max j:max => v (outPath j) (extraPath j) (quotientAt j)
local notation "inOrbit" v:max j:max => v (extraPath j) (inPath j) (quotientAt j)

local notation "held" d:max t:max => EndFamilyAt WB d (Lo d) Hi K₀ t δ
  (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) c
local notation "posC" d:max he:max x:max =>
  JainFirst.Unconditional.HomotopyEndBreakingPreglue.coordinates hQ W s p b d (K d) he x

local notation "outputs" d:max he:max sel:max v:max => OutputEndFrames hQ W s p b K a δ c d he sel v
local notation "inputs" d:max he:max sel:max v:max => InputEndFrames hQ W s p b K a δ c d he sel v

local notation "coveredAt" d:max t:max => EndFamilyAt.Covered hQ W s p b
  (K d) (K (!d)) (a d) (a (!d)) t δ c

open JainFirst.Unconditional.ContinuationEquationContinuity

local notation "outCovered" d:max v:max j:max X:max k:max =>
  (coveredAt d (neck j)) (outOrbit v j) X false k (inPath j) (extraPath j)
    (ContinuationStrip.map (member j)) (ContinuationStrip.energy (member j) +
      ContinuationStrip.energy (Strip.toContinuation (outOrbit v j)))
local notation "inCovered" d:max v:max j:max X:max k:max =>
  (coveredAt d (neck j)) (inOrbit v j) X true k (extraPath j) (outPath j)
    (ContinuationStrip.map (member j)) (ContinuationStrip.energy (member j) +
      ContinuationStrip.energy (Strip.toContinuation (inOrbit v j)))

/-- The selected profile is fixed before the representatives. Each representative has
one retained family, one test and one small correction at every sufficiently large
neck. All convergence hypotheses are on the physical strips and their energy. -/
theorem selected_moving_end_coverage
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) (hδ : 0 < δ) (d : Bool)
    (S₀ : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W S₀ s b)
    (hK : ∀ v, regK v)
    (hreg : ∀ i o : Chord d, (regH d i o) S₀ hStage (fun _ ↦ he) hδ
      (hPacket.2.2.2.2.2.1 s) (hPacket.2.2.2.2.2.2.1 s he) c) :
    ∃ (r η : ℝ) (sel : (orbitSel d) r η),
      RetainedProfileRegular hQ W (pSmooth d) p s b sel δ ∧
      (∃ v, (chosen d sel) v) ∧
      ∀ v, (chosen d sel) v →
        ∃ (X : ∀ j, (outputs d he sel v) j) (Y₀ : ∀ j, (inputs d he sel v) j),
          (∀ j, FullFibreReadoutNatural (X j).bounds.readout) ∧
          (∀ j, FullFibreReadoutNatural (Y₀ j).bounds.readout) ∧
          ∃ k > (0:ℝ),
            (∀ j : outConfig d sel, outCovered d v j (X j) k) ∧
            (∀ j : inConfig d sel, inCovered d v j (Y₀ j) k) := by
  refine Exists.elim (retained_moving_end_inverse hQ W s p b K a δ c
    ordinaryAxes H aL hPacket he hδ d S₀ hStage hK hreg) fun r hr ↦
    Exists.elim hr fun η hη ↦ Exists.elim hη fun sel hs ↦
      ⟨r,η,sel,hs.1,hs.2.1,fun v hv ↦ ?_⟩
  have hOut : ∀ j, ∃ X : (outputs d he sel v) j, FullFibreReadoutNatural X.bounds.readout := by
    intro j
    exact negative_natural_frames hQ W s p b (K d) (K (!d)) (a d) (a (!d)) (neck j) δ c he hδ.le
      (Subtype.property (Sigma.snd (wn j))).1
      (hPacket.2.2.2.2.2.1 s) (hPacket.2.2.2.2.2.2.1 s he)
      (i := inPath j) (x := outPath j) (y := extraPath j) (member j) (outOrbit v j)
  have hIn : ∀ j, ∃ X : (inputs d he sel v) j, FullFibreReadoutNatural X.bounds.readout := by
    intro j
    exact positive_natural_frames hQ W s p b (K d) (K (!d)) (a d) (a (!d)) (neck j) δ c he hδ.le
      (Subtype.property (Sigma.snd (wn j))).1
      (hPacket.2.2.2.2.2.1 s) (hPacket.2.2.2.2.2.2.1 s he)
      (i := outPath j) (x := inPath j) (y := extraPath j) (member j) (inOrbit v j)
  let X := fun j ↦ Classical.choose (hOut j)
  let Y₀ := fun j ↦ Classical.choose (hIn j)
  have hx : ∀ j, FullFibreReadoutNatural (X j).bounds.readout := fun j ↦
    Classical.choose_spec (hOut j)
  have hy : ∀ j, FullFibreReadoutNatural (Y₀ j).bounds.readout := fun j ↦
    Classical.choose_spec (hIn j)
  exact Exists.elim ((hs.2.2 v hv).2.2 X Y₀ 0) fun k hkb ↦
    Exists.elim hkb.2 fun N hb ↦
      ⟨X,Y₀,hx,hy,k,hkb.1,
        fun j ↦ negative_selected_cover hQ W s p b (K d) (K (!d)) (a d) (a (!d)) (neck j) δ c
          ordinaryAxes H aL hPacket he hδ.le (i := inPath j) (x := outPath j) (y := extraPath j)
          (member j) (outOrbit v j) (X j) (hx j) hkb.1 (hb.2.1 j),
        fun j ↦ positive_selected_cover hQ W s p b (K d) (K (!d)) (a d) (a (!d)) (neck j) δ c
          ordinaryAxes H aL hPacket he hδ.le (i := outPath j) (x := inPath j) (y := extraPath j)
          (member j) (inOrbit v j) (Y₀ j) (hy j) hkb.1 (hb.2.2 j)⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
