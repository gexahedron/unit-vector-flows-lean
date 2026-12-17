module

public import JainFirst.Unconditional.MovingCompositionInverse.Pieces
public import JainFirst.Unconditional.MovingCompositionInverse.Stationary
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry

/-! Identify the actual incoming or outgoing spectrum for the same matched middle chord in either order. -/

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

local instance movingSpectrumRetainedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingSpectrumRetainedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

local instance movingSpectrumRetainedBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingSpectrumRetainedJetProper : ProperSpace Jet := by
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

local instance movingSpectrumRetainedL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "hσ" => SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic (RemainingDart edge))
local notation "Feature" => (Point × (ℝ × Base))
local notation "KJet" => (Feature × (Point →L[ℝ] Feature))

local instance movingSpectrumRetainedKJetProper : ProperSpace KJet := by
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

open JainFirst.NativeInterface

theorem middle_spectrum
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) (d : Bool) (x : Finish d) :
    ∃ gap, AdmissibleWeight δ gap ∧ EndSpectralRealization Datum
      (lowerBrane G φ edge P₀ (contDiff_movingProfile_at_boundary WB d chordFinish))
      (upperBrane edge hR s) (fun _ x ↦ x) x gap := by
  let P := P₀
  let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile := hW
  let σ₁ : ContDiff ℝ ∞ (WB).incomingProfile :=
    contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
  let lb (d : Bool) := lowerBrane G φ edge P (contDiff_movingProfile_at_boundary WB d chordFinish)
  let outBrane := lowerBrane G φ edge P σ₀
  let inBrane := lowerBrane G φ edge P σ₁
  let high := upperBrane edge hR s
  have hFinishProfile : NativeCylindricalSelectedComparison.movingProfile WB d chordFinish =
      if d then (WB).incomingProfile else (WB).outgoingProfile := by
    rw [NativeCylindricalSelectedComparison.movingProfile,
      NativeCylindricalSelectedComparison.movingBoundaryClock_chordFinish]
    cases d <;> funext x <;> simp [PlanarGraphContinuation.height]
  have hSupp : (lb d).support = (Track d) chordFinish :=
    lowerBrane_support G φ edge P (contDiff_movingProfile_at_boundary WB d chordFinish)
  cases d
  · have h : lb false = outBrane :=
      equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary WB false chordFinish)
        σ₀ hFinishProfile
    let g : HamiltonianChord Datum outBrane.support high.support :=
      ⟨x.val, (congrArg BraneData.support h) ▸ (hSupp.symm ▸ x.property.1 :
        x.val chordStart ∈ (lb false).support),x.property.2⟩
    obtain ⟨gap,hGap,hSpec⟩ := (hPacket.2.2.2.2.2.1 s p b g).1
    exact ⟨gap,hGap,movingSpectra_congr_braneAndChord rfl h.symm rfl hSpec⟩
  · have h : lb true = inBrane :=
      equal_lowerBrane_of_equalProfiles P (contDiff_movingProfile_at_boundary WB true chordFinish)
        σ₁ hFinishProfile
    let g : HamiltonianChord Datum inBrane.support high.support :=
      ⟨x.val, (congrArg BraneData.support h) ▸ (hSupp.symm ▸ x.property.1 :
        x.val chordStart ∈ (lb true).support),x.property.2⟩
    obtain ⟨gap,hGap,hSpec⟩ := (hPacket.2.2.2.2.2.2.1 s he p b g).1
    exact ⟨gap,hGap,movingSpectra_congr_braneAndChord rfl h.symm rfl hSpec⟩
end JainFirst.Pairwise.NativeCylindricalSelectedComparison
