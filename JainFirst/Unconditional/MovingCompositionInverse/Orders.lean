module

public import JainFirst.Unconditional.MovingCompositionInverse.Variation
public import JainFirst.Unconditional.MovingCompositionFrames.Application
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry

/-! Identify the actual endpoint branes, their clocks and the two translated coefficients. -/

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

local instance movingOrdersRetainedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingOrdersRetainedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

local instance movingOrdersRetainedBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingOrdersRetainedJetProper : ProperSpace Jet := by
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

local instance movingOrdersRetainedL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "hσ" => SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic (RemainingDart edge))
local notation "Feature" => (Point × (ℝ × Base))
local notation "KJet" => (Feature × (Point →L[ℝ] Feature))

local instance movingOrdersRetainedKJetProper : ProperSpace KJet := by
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

theorem left_boundary (d : Bool) {T r : ℝ} (h : r ≤ T) :
    (LowB d) (stripParameter (r+T)) =
      lowerBrane G φ edge P₀ (profile_smooth WB d T (stripParameter r)) := by
  refine (gaugeImage_outgoingLower_eq_movingLower G φ edge P₀ WB d hW
    (stripParameter (r+T))).trans ?_
  apply equal_lowerBrane_of_equalProfiles
  unfold movingProfile profile
  rw [compactClock_left d h]

theorem right_boundary (d : Bool) {T r : ℝ} (h : 1 - T ≤ r) :
    (LowB (!d)) (stripParameter (r-T)) =
      lowerBrane G φ edge P₀ (profile_smooth WB d T (stripParameter r)) := by
  refine (gaugeImage_outgoingLower_eq_movingLower G φ edge P₀ WB (!d) hW
    (stripParameter (r-T))).trans ?_
  apply equal_lowerBrane_of_equalProfiles
  unfold movingProfile profile
  rw [compactClock_right d h]

theorem middle_boundary (d : Bool) {T r : ℝ} (h : r ∈ Icc (1-T) T) :
    (LowB d) chordFinish =
      lowerBrane G φ edge P₀ (profile_smooth WB d T (stripParameter r)) := by
  refine (gaugeImage_outgoingLower_eq_movingLower G φ edge P₀ WB d hW chordFinish).trans ?_
  apply equal_lowerBrane_of_equalProfiles
  unfold movingProfile profile
  rw [compactClock_middle d h]

theorem left_coefficient (d : Bool) (c : Λ × Λ) {T : ℝ} (ht : 1 ≤ T)
    (z : Point) (hz : z.1 ≤ T) :
    AgreesAt (Problem d c T)
      ((K d).family.data (shiftedParameter (a d) T c.1)) z (z+(T,0)) := by
  constructor
  · intro y
    rw [show z+(T,0) = (z.1+T,z.2) by ext <;> simp]
    exact data_hamiltonian_left (K d).family (K (!d)).family _ _ ht hz z.2 y
  · intro y
    rw [show z+(T,0) = (z.1+T,z.2) by ext <;> simp]
    exact data_structure_member (K d).family (K (!d)).family (K d).family _ _ _ T z.1 (z.1+T) z.2 y

theorem right_coefficient (d : Bool) (c : Λ × Λ) {T : ℝ} (ht : 1 ≤ T)
    (z : Point) (hz : 1 - T ≤ z.1) :
    AgreesAt (Problem d c T)
      ((K (!d)).family.data (shiftedParameter (a (!d)) T c.2)) z (z+(-T,0)) := by
  constructor
  · intro y
    rw [show z+(-T,0) = (z.1-T,z.2) by ext <;> simp [sub_eq_add_neg]]
    exact data_hamiltonian_right (K d).family (K (!d)).family _ _ ht hz z.2 y
  · intro y
    rw [show z+(-T,0) = (z.1-T,z.2) by ext <;> simp [sub_eq_add_neg]]
    exact data_structure_member (K d).family (K (!d)).family (K (!d)).family _ _ _ T z.1 (z.1-T) z.2 y

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
