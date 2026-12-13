module

public import JainFirst.Unconditional.MovingCompositionInverse.Bound
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Pairwise.NativeRelativeContinuationMovingRelative

/-! The actual shifted composition derivative converges in the middle frame on the full growing region. -/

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

local instance movingDefectRetainedTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingDefectRetainedTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

local instance movingDefectRetainedBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingDefectRetainedJetProper : ProperSpace Jet := by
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

local instance movingDefectRetainedL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "hσ" => SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic (RemainingDart edge))
local notation "Feature" => (Point × (ℝ × Base))
local notation "KJet" => (Feature × (Point →L[ℝ] Feature))

local instance movingDefectRetainedKJetProper : ProperSpace KJet := by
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

local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

open JainFirst.Native.Slice.Block (stripWeightLogDerivative stripFibreJetField)

theorem central_defect
    (C₀ : NeckChart (retainedData hQ W p s b) j.1) (hs : u.regionSmall C₀)
    (N : Symbol) (hn : ∀ᵐ z ∂ν, ∀ j : Triple,
      N z j = j.2.1 + C₀.field (z.2,0) j.2.2) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ᵐ z ∂ν, z ∈ (Ω T) →
      let B := C₀.fromModel (u.restored T).tube
      ‖(stripSmoothWeightSpliceSymbol (u.restored T).stateSymbol δ z).comp
        (stripFibreJetField B z) - (B z).comp (stripSmoothWeightSpliceSymbol N δ z)‖ ≤ ε := by
  obtain ⟨L,hL,hc⟩ := u.central_bound C₀ hs
  obtain ⟨C,hC,hf⟩ := C₀.field_control
  let D := max L C
  have hl : L ≤ D := le_max_left _ _
  have hj : C ≤ D := le_max_right _ _
  have hk : 0 ≤ D := hL.trans hl
  let A := D * (1 + D) + D * D * (1 + D) + D
  intro ε hε
  let η := ε/(A+1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hη : 0 < η := by unfold η; positivity
  have hε' : A * η ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le) ?_
    unfold η
    rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r,hr,hf⟩ := hf η hη
  filter_upwards [hc,hs (min η r) (lt_min hη hr),
    eventually_ge_atTop (4 : ℝ)] with T hb hsmall ht
  let S := u.restored T
  have hT : T ≤ u.neck T := le_max_right _ _
  have he := translatedData_exact_middle (K d).family (K (!d)).family (a d) (a (!d)) (u.neck T) c
  filter_upwards [stripSmoothWeightSpliceSymbol_ae S.stateSymbol δ,
    stripSmoothWeightSpliceSymbol_ae N δ,hn,S.physicalSymbol,Floer.openStrip_ae]
    with z hu hm hn' hp hz
  intro hz'
  have hu' (j : Triple) : stripSmoothWeightSpliceSymbol S.stateSymbol δ z j =
      j.2.1 + S.tube.continuationPrincipalInFrame (Problem d c (u.neck T)) z 0 j.2.2 +
      fderiv ℝ (S.tube.continuationZerothResidualInFrame (Problem d c (u.neck T)) z) 0 j.1 -
      stripWeightLogDerivative δ z.1 • j.1 := by rw [hu,hp]
  have hm' (j : Triple) : stripSmoothWeightSpliceSymbol N δ z j =
      j.2.1 + C₀.field (z.2,0) j.2.2 - stripWeightLogDerivative δ z.1 • j.1 := by
    rw [hm,hn']
  have hi : z.1 ∈ Icc (1-u.neck T) (u.neck T) := by
    have hh := abs_lt.mp (show |z.1| < 7*T/16 from hz')
    constructor <;> linarith
  have hx : ∀ᶠ w in 𝓝 z, S.tube.tube (w,0) ∈
      C₀.chart.source := by
    filter_upwards [(isOpen_spatialSpliceFramePatch T 1).mem_nhds hz',stripClosed_mem_nhds hz]
      with w hw hw'
    exact (hsmall w ⟨hw,hw'⟩).1
  have H := (hsmall z ⟨hz',Ioo_subset_Icc_self hz⟩).2
  have HF := hf z.2 (Ioo_subset_Icc_self hz) _ (H.1.trans (min_le_right _ _))
  have HB := (hb.2.2 z ⟨hz',hz⟩).2.2
  have hJ := he.complexStructure z.1 hi z.2
  refine (C₀.pointwise S.tube hz (Problem d c (u.neck T))
    hJ (fun y ↦ (he.hamiltonian z.1 hi z.2 y).trans
      (retainedData_hamiltonian_zero hQ W s p b z.2 y)) _ _ hu' hm' hx hk hη.le
    (HB.1.trans hl) (HB.2.2.trans hl) ((H.2 hz).trans (min_le_left _ _))
    ⟨HF.1,HF.2.1.trans hj,HF.2.2.1.trans hj,HF.2.2.2⟩).trans hε'
end MovingFrames

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
