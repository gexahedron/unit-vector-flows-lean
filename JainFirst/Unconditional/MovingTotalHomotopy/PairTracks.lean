module
public import JainFirst.Unconditional.MovingTotalHomotopy.Value
public import JainFirst.Unconditional.MovingTotalHomotopy.Splice
public import JainFirst.Unconditional.MovingTotalHomotopy.Shape

public import JainFirst.Unconditional.MovingCompositionCoverage.Branch
public import JainFirst.Unconditional.MovingCompositionCoverage.Compare
public import JainFirst.Unconditional.MovingCompositionCoverage.Exhaust
public import JainFirst.Unconditional.MovingCompositionCoverage.Density
public import JainFirst.Unconditional.MovingEndInverse.ReadFar
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationSelection
import all JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Unconditional.MovingCompositionFrames.Retained

/-! The same fixed composition correction tracks its two original rigid legs on overlapping half strips. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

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
set_option maxHeartbeats 14000000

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

local instance movingTotalPairTracksTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingTotalPairTracksTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

local instance movingTotalPairTracksBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingTotalPairTracksJetProper : ProperSpace Jet := by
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

local instance movingTotalPairTracksL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


open JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.MovingCompositionCoverage
  JainFirst.Pairwise.NativeSelectedContinuationSection
open Module

variable {d : Bool} {c : Λ × Λ} {j : RigidPairs hQ W s p b K a δ d}
  (Z : MovingFrames hQ W s p b K a δ d c j)


open JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.MovingEndInverse
  JainFirst.Pairwise.NativeRelativeContinuation

local notation "u₁" => j.2.2.2.1.val
local notation "u₂" => j.2.2.2.2.val
local notation "solution" t:max => ContinuationStrip (Problem d c t) ((RoundTrack d) t)
  (fun _ ↦ High) j.2.2.1.val j.2.1.val
local notation "dataAt" => (fun t ↦ Problem d c t)
local notation "extraAt" => fullPaths hQ W s p b


open JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Unconditional.ContinuationBreakingPreglue

theorem MovingFrames.tracks : Tracks (Left j) (Right j) Z.preglue (fun R ↦ -R) id := by
  obtain ⟨ψ,Q₀,Q₁,hc,ho,hl,hh,hg⟩ := Z.splice
  let C := zeroHCoordinatesOfChart Datum (retainedData_hamiltonian_zero hQ W s p b)
    j.1 ψ hc ho Q₀ Q₁ hl hh
  refine splice_tracks (g := j.1) C (u₁).atInput (u₂).atOutput pair_gap ?_
  filter_upwards [hg] with R hR z hz
  simp only [id_eq,neg_add_cancel,zero_div,sub_zero,
    show (R - -R)/2 = R by ring,Prod.mk.eta]
  exact hR.1 hz

theorem MovingFrames.corrected_near (hδ : 0 ≤ δ) (q : Z.CorrectionTail)
    {Y : ℝ → C(Square,Target)}
    (hY : ∀ᶠ T in atTop, ∃ h : q.start ≤ T, Y T = q.read T h) :
    Tendsto (fun T ↦ dist (Y T) (Z.preglue T)) atTop (𝓝 0) := by
  have hIso := JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry DartR
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r,hr,hd⟩ := uniform_correction Z.coefficients hIso hδ hε
  filter_upwards [q.small _ hr,hY] with T ht he
  obtain ⟨h,hh⟩ := he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,hh]
  exact hd (Z.equation T (q.start_le.trans h)) (q.state T h) (q.capture T h).1.1 (ht h)

theorem MovingFrames.tracks_corrected (hδ : 0 ≤ δ) (q : Z.CorrectionTail)
    {Y : ℝ → C(Square,Target)}
    (hY : ∀ᶠ T in atTop, ∃ h : q.start ≤ T, Y T = q.read T h) :
    Tracks (Left j) (Right j) Y (fun R ↦ -R) id :=
  (Z.tracks hQ W s p b K a δ).close (Z.corrected_near hQ W s p b K a δ hδ q hY)

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
