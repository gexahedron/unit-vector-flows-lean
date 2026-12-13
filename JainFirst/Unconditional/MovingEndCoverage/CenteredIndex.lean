module

public import JainFirst.Unconditional.MovingEndCoverage.FixedIncrementSymbolImage
public import JainFirst.Unconditional.MovingEndCoverage.FixedIncrementIndex
public import JainFirst.Unconditional.MovingEndInverse.Index
public import JainFirst.Unconditional.MovingEndInverse.Adopt
public import JainFirst.Unconditional.MovingEndInverse.EnergyBound
public import JainFirst.Unconditional.MovingEndFrames.Selected
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected

/-! Transfer the index of the actual fixed-increment derivative to the
centred original section over the same recovered moving strip. -/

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

local instance sameQCenteredIndexTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance sameQCenteredIndexTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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
local instance sameQCenteredIndexLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

open JainFirst.Unconditional.RelativeContinuationFredholm
open JainFirst.Unconditional.RelativeIdentityRegularity.Adoption
open JainFirst.Pairwise.NativeRelativeContinuationUniversal

local notation "retained" d:max t:max => EndFamilyAt WB d (Lo d) Hi K₀ t δ
  (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) c
local notation "chosenAt" d:max t:max v:max => NativeSectionChosen hQ W s p b
  (K d) (K (!d)) (a d) (a (!d)) (t,c) v δ

variable {T₀ : ℝ} {left right : C(Square,Target)} {centre : ℝ → C(Square,Target)}
  {clock : ℝ → ℝ} (d : Bool) (X : retained d T₀ left right centre clock)
  {Vphase : Point → Fibre ≃L[ℝ] Fibre} {J₀ : InteriorPhaseTest Fibre}
  {side : Bool} {M : ℝ}
  (tail : EndTail WB d (Lo d) Hi K₀ T₀ δ
    (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) c X Vphase J₀ side M)

/-- Mark exactly the native strip that reads the chosen tail state. The
source index is at the original relative datum and the actual solved neck.
No continuity, end coverage, or new choice of correction is part of the claim. -/
theorem EndTail.eventually_same_native_index_zero
    (ordinaryAxes : Dart E → Vec3) {εH : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily εH) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) (hδ : 0 ≤ δ) (hM : 0 < M)
    (hPhaseNZ : ∀ᶠ R in atTop, ∀ (h : tail.start ≤ R),
      let E₀ := X.equation R (tail.start_le.trans h)
      ∀ phase : StripW1p δ E₀.planes 4 →L[ℝ] ℝ,
        (∀ y, phase y = ∫ z, J₀.cutoff (z+(breakingShift side R,0)) *
          (Real.exp (-δ * |z.1|) *
            J₀.covector (Vphase (z+(breakingShift side R,0)) ((E₀.tube.frame 0 z).symm (y.val z).1))) ∂ν) →
        phase ≠ 0) :
    ∀ᶠ R in atTop, ∀ (h : tail.start ≤ R) (i o : Chord d)
      (v : solH d (tail.length R h) i o), v.map = tail.read R h →
        AtMovingIndex hQ W s p b K a δ c d (tail.length R h) i o v 0 := by
  have hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate := (symp).isNondegenerate
  have hI := EndTail.eventually_joint_and_fixedState_index WB d (Lo d) Hi K₀ T₀ δ
    (Family.family (K d)) (Family.family (K (!d))) (a d) (a (!d)) c tail hω hδ hM hPhaseNZ
  obtain ⟨ε,hε,r,hr,_,hAssembly⟩ := EndEquation.fixedIncrement_symbol_image
    WB d (Lo d) Hi K₀ T₀ δ (Family.family (K d)) (Family.family (K (!d)))
    (a d) (a (!d)) c X.bounds hω hδ
  have hOutgoing := hPacket.2.2.2.2.2.1 s
  have hIncoming := hPacket.2.2.2.2.2.2.1 s he
  filter_upwards [hI,tail.small ε hε] with R hIR hSmall h i o v hv
  let E₀ := X.equation R (tail.start_le.trans h)
  let q := tail.state R h
  let T := tail.length R h
  let U₀ := relativeMovingTube WB d E₀.tube T₀ T
  have hx : ‖q.1‖ < ε := (_root_.norm_fst_le q).trans_lt (hSmall h)
  have hσ : |q.2| < ε := by rw [← Real.norm_eq_abs]; exact (_root_.norm_snd_le q).trans_lt (hSmall h)
  have hU : U₀.map q.1 = v.map := hv.symm
  have hEnd : ContinuationStripFullEndJets v δ :=
    movingRelativeContinuation_fullEndJets_of_retainedRates hQ W s p b hOutgoing hIncoming
      (K d) (K (!d)) (a d) (a (!d)) T c v
  obtain ⟨hrU,hECore,hCore,hMap,⟨N,hN,hDerivative⟩,g,hg⟩ :=
    hAssembly E₀ q.1 hx hσ v hU hEnd
  let S := U₀.shrink r hr hrU
  obtain ⟨packet,Bparam,hNative,hFred,_,_⟩ :=
    exists_retainedMovingCoefficientPacket_native_fredholm_onto hQ W s p b
      (K d) (K (!d)) (a d) (a (!d)) (T,c) v hOutgoing hIncoming
  let Pv : chosenAt d T v := ⟨packet.reference,packet.sectionMap,_,Bparam,hNative,hFred⟩
  let Uv := relativeMovingTube WB d Pv.reference.tube T T
  have hZero : Uv.map 0 = v.map :=
    (relativeMovingTube_map_reference WB d Pv.reference.tube T 0).trans Pv.reference.map_zero
  have hSelf : T ∈ Ioo (T-1) (T+1) := by constructor <;> linarith
  obtain ⟨_,_,gv,hgv⟩ := MovingReferenceReadout.adopt WB d (Lo d) Hi K₀ T δ Pv.reference
    hδ hSelf 0 Pv.reference.tube.zero_mem_region v hZero hEnd
  have hTrace : matchingTraces S q.1 Uv 0 := by
    intro u
    constructor
    · intro w
      have hS : (S.frame q.1 (u,0) : Fibre ≃L[ℝ] Fibre) = U₀.frame q.1 (u,0) :=
        U₀.shrink_frame r hr hrU (S.core_subset_region hCore)
          (show ((u,0) : Point) ∈ Floer.closedStrip from ⟨le_rfl,zero_le_one⟩)
      have hL := (selected_end_traces hQ W s p b (K d) (K (!d)) (a d) (a (!d))
        T₀ δ c hδ E₀ q.2 q.1 hECore u w).1
      have hLv := RetainedMovingReferenceReadout.actualLowerTangent hQ W s p b
        (K d) (K (!d)) (a d) (a (!d)) (T,c) v Pv.reference T 0
        Pv.reference.tube.zero_mem_core u w
      change S.frame q.1 (u,0) w ∈ E₀.planes false u ↔ Uv.frame 0 (u,0) w ∈ Pv.reference.planes false u
      rw [hS]
      refine hL.trans ?_
      have hUL : U₀.map q.1 = Uv.map 0 := hU.trans hZero.symm
      change (lowerSlice G φ edge hRef Up hUp WB axes d T (stripParameter u)).TangentAt
        (stripMap (U₀.map q.1) (u,0)) w ↔ Uv.frame 0 (u,0) w ∈ Pv.reference.planes false u
      rw [hUL]
      exact hLv.symm
    · intro w
      have hS : (S.frame q.1 (u,1) : Fibre ≃L[ℝ] Fibre) = U₀.frame q.1 (u,1) :=
        U₀.shrink_frame r hr hrU (S.core_subset_region hCore)
          (show ((u,1) : Point) ∈ Floer.closedStrip from ⟨zero_le_one,le_rfl⟩)
      have hJ := (selected_end_traces hQ W s p b (K d) (K (!d)) (a d) (a (!d))
        T₀ δ c hδ E₀ q.2 q.1 hECore u w).2
      have hJv := RetainedMovingReferenceReadout.actualUpperTangent hQ W s p b
        (K d) (K (!d)) (a d) (a (!d)) (T,c) v Pv.reference T 0
        Pv.reference.tube.zero_mem_core u w
      change S.frame q.1 (u,1) w ∈ E₀.planes true u ↔ Uv.frame 0 (u,1) w ∈ Pv.reference.planes true u
      rw [hS]
      refine hJ.trans ?_
      have hUL : U₀.map q.1 = Uv.map 0 := hU.trans hZero.symm
      change (upperBrane edge hR s).TangentAt
        (stripMap (U₀.map q.1) (u,1)) w ↔ Uv.frame 0 (u,1) w ∈ Pv.reference.planes true u
      rw [hUL]
      exact hJv.symm
  have hComparison := hg.state_index hgv hω hCore v hMap hZero hTrace hδ hN
    (L := Pv.stateDerivative) Pv.properties.2.2.2.2.1 Pv.stateFredholm
  have hFixed : (stripJetOperator δ E₀.planes 4 N).index = 0 := by
    rw [← hDerivative]
    exact (hIR h).2.2.2
  exact ⟨Pv,hComparison.2.symm.trans hFixed⟩

/--
info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_same_native_index_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_same_native_index_zero

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
