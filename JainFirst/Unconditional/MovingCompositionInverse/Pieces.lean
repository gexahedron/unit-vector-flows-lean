module

public import JainFirst.Unconditional.MovingCompositionInverse.Component
public import JainFirst.Unconditional.MovingCompositionInverse.Shift

/-! The two moving exterior operators on the original weighted space, with their actual boundary gauges. -/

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

local instance movingPiecesRetainedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingPiecesRetainedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

local instance movingPiecesRetainedBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingPiecesRetainedJetProper : ProperSpace Jet := by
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

local instance movingPiecesRetainedL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "hσ" => SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic (RemainingDart edge))
local notation "Feature" => (Point × (ℝ × Base))
local notation "KJet" => (Feature × (Point →L[ℝ] Feature))

local instance movingPiecesRetainedKJetProper : ProperSpace KJet := by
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

theorem left_model
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (hδ : 0 < δ) (he : edge ∉ s) : Nonempty (u.comparisonModel 0) := by
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ F := inferInstance
  obtain ⟨C,x,⟨g⟩,hx,hm,hEnd,N,hN,_,hs,hinv⟩ :=
    moving_rigid_component hQ W s p b K a δ ordinaryAxes H aL hPacket hδ he d
      j.1 j.2.1 j.2.2.2.1.val j.2.2.2.1.property
  refine moving_exterior_model (hσ).isNondegenerate u.coefficients g hx
    j.2.2.2.1.val hm hEnd N hN hs hinv hδ.le 0 (-δ) (by simp [abs_of_pos hδ])
    (fun T ↦ Problem d c (u.neck T)) (fun T ↦ Problem d 0 (u.neck T))
    (fun T ↦ u.preglue (u.neck T)) (fun T ↦ u.restored T)
    (fun _ _ _ ↦ rfl) u.left_variation ?_ ?_ ?_
  · filter_upwards [u.actual_splice,eventually_ge_atTop u.start,eventually_ge_atTop (32 : ℝ)]
      with T h ht hT z hz
    have hr : z.1 < -T/16 := hz.1
    have hf := left_coefficient hQ W s p b K a d 0 (show 1 ≤ T by linarith) z (by linarith)
    simp only [Prod.fst_zero,shiftedParameter_zero] at hf
    refine ⟨(h z hz.2).1 (by linarith),?_,?_,?_⟩
    · rw [u.neck_eq ht]
      exact hf
    · rw [abs_of_neg (show z.1 < 0 by linarith)]
      linarith
    · rw [ite_eq_right (show ¬ 0 ≤ z.1 by linarith)]
  · filter_upwards [eventually_ge_atTop u.start,eventually_ge_atTop (32 : ℝ)] with T ht hT r hr
    have hf : r < -T/16 := hr
    change (LowB d) (stripParameter (r+T)) =
      lowerBrane G φ edge P₀ (profile_smooth WB d (u.neck T) (stripParameter r))
    rw [u.neck_eq ht]
    exact left_boundary (G := G) (φ := φ) (edge := edge) (axes := axes) W d (by linarith)
  · exact Eventually.of_forall fun _ _ _ ↦ gaugeImage_upper_eq_upper edge WB d s _

theorem right_model
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (hδ : 0 < δ) (he : edge ∉ s) : Nonempty (u.comparisonModel 2) := by
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ F := inferInstance
  obtain ⟨C,x,⟨g⟩,hx,hm,hEnd,N,hN,_,hs,hinv⟩ :=
    moving_rigid_component hQ W s p b K a δ ordinaryAxes H aL hPacket hδ he (!d)
      j.2.2.1 (nextStart hQ W s p b d j.1) j.2.2.2.2.val j.2.2.2.2.property
  refine moving_exterior_model (hσ).isNondegenerate u.coefficients g hx
    j.2.2.2.2.val hm hEnd N hN hs hinv hδ.le 2 δ (by simp [abs_of_pos hδ])
    (fun T ↦ Problem d c (u.neck T)) (fun T ↦ Problem d 0 (u.neck T))
    (fun T ↦ u.preglue (u.neck T)) (fun T ↦ u.restored T)
    (fun _ _ _ ↦ rfl) u.right_variation ?_ ?_ ?_
  · filter_upwards [u.actual_splice,eventually_ge_atTop u.start,eventually_ge_atTop (32 : ℝ)]
      with T h ht hT z hz
    have hr : T/16 < z.1 := hz.1
    have hf := right_coefficient hQ W s p b K a d 0 (show 1 ≤ T by linarith) z (by linarith)
    simp only [Prod.snd_zero,shiftedParameter_zero] at hf
    refine ⟨(h z hz.2).2 (by linarith),?_,?_,?_⟩
    · rw [u.neck_eq ht]
      exact hf
    · rw [abs_of_pos (show 0 < z.1 by linarith)]
      linarith
    · rw [ite_eq_left (show 0 ≤ z.1 by linarith)]
  · filter_upwards [eventually_ge_atTop u.start,eventually_ge_atTop (32 : ℝ)] with T ht hT r hr
    have hf : T/16 < r := hr
    change (LowB (!d)) (stripParameter (r+(-T))) =
      lowerBrane G φ edge P₀ (profile_smooth WB d (u.neck T) (stripParameter r))
    rw [u.neck_eq ht,← sub_eq_add_neg]
    exact right_boundary (G := G) (φ := φ) (edge := edge) (axes := axes) W d (by linarith)
  · exact Eventually.of_forall fun _ _ _ ↦ gaugeImage_upper_eq_upper edge WB (!d) s _

end MovingFrames

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
