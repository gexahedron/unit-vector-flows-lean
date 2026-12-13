module

public import JainFirst.Unconditional.MovingCompositionInverse.Defect
public import JainFirst.Unconditional.MovingCompositionInverse.Spectrum
import all JainFirst.Native.BlockF2ClosedCore

/-! The stationary model for either moving composition, with both trace maps on the full central patch. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.ContinuationActualIndexAttachment
  JainFirst.Pairwise.NativeSelectedContinuationSection
open MeasureTheory
open scoped ENNReal
open JainFirst.Private.OriginalCompositionHeldSingleRestoration
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalRegularity.Aligned
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Validation.CompositionAugmentedCoefficients
open JainFirst.Validation.CompositionAugmentedWholeJets
open JainFirst.Validation.CompositionRestoredRows
open JainFirst.Validation.CompositionHeldInput

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 28000000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "DartR" => RemainingDart edge
local notation "Target" => (CobordismFixedBoundaryAmbient (DartR → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel DartR))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "J" => (Bool ⊕ DartR)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R2 × R2)) × (DartR → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "F" => (Clock × (ℝ × (ℝ × Base)))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion DartR)

local instance movingMiddleRetainedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingMiddleRetainedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)


local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "Track" => JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB axes


local notation "RoundTrack" d:max => lowerTrack G edge hRef Up hUp WB axes d
local notation "P₀" => originalHeightData hRef Up hUp axes (∅, false)
local notation "Jlow" d:max => lowerEmbedding G φ edge P₀ (profile_smooth WB d 0 chordStart)
local notation "Jup" => upperEmbedding edge hR s
local notation "Jet" => (F × (Point →L[ℝ] F))

local instance movingMiddleRetainedBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingMiddleRetainedJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "ChartModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))
variable (K : ∀ d : Bool, Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) d)
    (a : Bool → HilbertParameters) (δ : ℝ)
local notation "Pairs" d:max => RigidPairs hQ W s p b K a δ d
local notation "Reg" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)
set_option quotPrecheck false
local notation "High" => (upperBrane edge hR s).support
local notation "S₀" => JainFirst.Floer.closedStrip
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)
local notation "Problem" d:max c:max T:max => translatedData (K d).family (K (!d)).family
  (a d) (a (!d)) T c
local notation "Middle" j:max => sphereCoords ((j).1.val chordStart)
local notation "Left" j:max => (j).2.2.2.1.val.map
local notation "Right" j:max => (j).2.2.2.2.val.map

local instance movingMiddleRetainedL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "hσ" => SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic (RemainingDart edge))
local notation "Feature" => (Point × (ℝ × Base))
local notation "KJet" => (Feature × (Point →L[ℝ] Feature))

local instance movingMiddleRetainedKJetProper : ProperSpace KJet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ KJet

local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "hW" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (NativeCylindricalTestWindow.C WB + 1)
local notation "LowB" d:max => regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge)
  (a := axes) hRef Up hUp WB d
local notation "HighB" d:max => regularityMovingUpperBrane (edge := edge) WB s d
local notation "Start" d:max => HamiltonianChord Datum ((Track d) chordStart) High
local notation "Finish" d:max => HamiltonianChord Datum ((Track d) chordFinish) High
local notation "Sol" d:max x:max y:max => ContinuationStrip
  (AdmissibleContinuationFamily.data (Family.family (K d)) (a d))
    (Track d) (fun _ ↦ High) (Subtype.val x) (Subtype.val y)
local notation "At" d:max x:max y:max u:max k:max => MovingAtIndex hQ W s p b (K d) δ (a d) x y u k



open JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionError

variable {d : Bool} {c : Λ × Λ}
local notation "Frames" d:max c:max j:max => MovingFrames hQ W s p b K a δ d c j

namespace MovingFrames

variable {hQ W s p b K a δ} {j : RigidPairs hQ W s p b K a δ d}
  (u : MovingFrames hQ W s p b K a δ d c j)

open JainFirst.Unconditional.CompactCompositionInverse
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)
local notation "Ω" T:max => spatialSpliceFramePatch T 1

theorem central_model
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) :
    Nonempty (u.comparisonModel 1) := by
  obtain ⟨N,hs⟩ := u.chosen ordinaryAxes H aL hPacket he
  let σ := contDiff_movingProfile_at_boundary WB d chordFinish
  let lo := lowerBrane G φ edge P₀ σ
  let hi := upperBrane edge hR s
  let _ : lo.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : hi.model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  have hl := lowerBrane_isLagrangian G φ edge P₀ σ
  have hu := upperBrane_isLagrangian edge hR s
  have hl' : lo.support = (Track d) chordFinish := lowerBrane_support G φ edge P₀ σ
  obtain ⟨gap,hGap,hSpec⟩ := middle_spectrum hQ W s p b δ ordinaryAxes H aL hPacket he d j.1
  obtain ⟨M,hm,hds,hI⟩ :=
    N.stationary hσ lo hi hl hu hl' rfl hGap.1.le hGap.2 hSpec
  obtain ⟨L,hL,hB⟩ := u.central_bound N hs
  let B := fun T ↦ N.fromModel (u.restored T).tube
  let D := fun T ↦ N.toModel (u.restored T).tube
  refine ⟨⟨N.planes,stripSmoothWeightSpliceSymbol M δ,hds,hI,B,D,L,L,L,L,hL,hL,hL,hL,?_,?_⟩⟩
  · filter_upwards [hB,hs 1 zero_lt_one,eventually_ge_atTop (4 : ℝ)] with T hb h ht
    let S := u.restored T
    have low (r) (hz : (r,0) ∈ (Ω T)) :
        MapsTo (B T (r,0)) (N.planes false r) (S.planes false r) ∧
        MapsTo (D T (r,0)) (S.planes false r) (N.planes false r) := by
      have hw := abs_lt.mp (show |r| < 7*T/16 from hz)
      have hn : T ≤ u.neck T := le_max_right _ _
      have hw' : r ∈ Icc (1 - u.neck T) (u.neck T) := by constructor <;> linarith
      have hEq : lo = lowerBrane G φ edge P₀ (profile_smooth WB d (u.neck T) (stripParameter r)) :=
        (gaugeImage_outgoingLower_eq_movingLower G φ edge P₀ WB d hW chordFinish).symm.trans
          (middle_boundary (G := G) (φ := φ) (edge := edge) (axes := axes) W d hw')
      have hmem : stripMap (S.tube.map 0) (r,0) ∈ lo.support := by
        rw [hEq,lowerBrane_support]
        change S.tube.map 0 (stripParameter r,chordParameter 0) ∈ (RoundTrack d) (u.neck T) (stripParameter r)
        rw [show chordParameter (0 : ℝ) = chordStart from projIcc_of_mem zero_le_one chordStart.property]
        exact (S.full_sides _ S.tube.zero_mem_region r).1
      refine N.trace S.tube (z := (r,0)) ⟨le_rfl,zero_le_one⟩ lo hl.isSmoothEmbedding N.low
        (by rw [hl']; exact N.lower) _ hmem ?_
        (h _ ⟨hz,show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩⟩).1
      rw [hEq]
      exact S.lower_tangent 0 S.tube.zero_mem_core r
    have high (r) (hz : (r,1) ∈ (Ω T)) :
        MapsTo (B T (r,1)) (N.planes true r) (S.planes true r) ∧
        MapsTo (D T (r,1)) (S.planes true r) (N.planes true r) := by
      have hmem : stripMap (S.tube.map 0) (r,1) ∈ hi.support := by
        change S.tube.map 0 (stripParameter r,chordParameter 1) ∈ High
        rw [show chordParameter (1 : ℝ) = chordFinish from projIcc_of_mem zero_le_one chordFinish.property]
        exact (S.full_sides _ S.tube.zero_mem_region r).2
      exact N.trace S.tube (z := (r,1)) ⟨zero_le_one,le_rfl⟩ hi hu.isSmoothEmbedding N.high
        N.upper _ hmem (S.upper_tangent 0 S.tube.zero_mem_core r)
        (h _ ⟨hz,show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩⟩).1
    refine ⟨hb.2.1,hb.1,fun s ↦ ⟨fun hz ↦ (low s hz).1,fun hz ↦ (high s hz).1⟩,
      fun s ↦ ⟨fun hz ↦ (low s hz).2,fun hz ↦ (high s hz).2⟩,?_,?_⟩
    · intro z hz x
      exact (N.invertible S.tube hz.2 (h _ hz).1).inverse_apply_self x
    · intro z hz
      have hw := hb.2.2 z hz
      exact ⟨hw.2.2.1,hw.2.2.2.1,hw.1,hw.2.1⟩
  · intro ε hε
    filter_upwards [u.central_defect N hs M hm ε hε] with T ht
    filter_upwards [ht] with z hz hp
    change ‖_ - (B T z).comp (stripSmoothWeightSpliceSymbol M δ
      (z + ((0 : ℝ),0)))‖ ≤ ε
    rw [show ((0:ℝ),(0:ℝ)) = (0 : Point) from rfl,add_zero]
    exact hz hp

end MovingFrames

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
