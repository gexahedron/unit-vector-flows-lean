module

public import JainFirst.Unconditional.FixedContinuationFiniteness.Application
public import JainFirst.Validation.CompositionSelectedInitialRestoration
public import JainFirst.Unconditional.MovingCompositionFrames.Bounds

/-! Apply the moving restorations to the same selected preglues as the physical estimate. -/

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

local instance compositionApplicationTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance compositionApplicationTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

local instance compositionApplicationBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance compositionApplicationJetProper : ProperSpace Jet := by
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

local instance compositionApplicationL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


open JainFirst.Validation.CompositionWindowFourths
  JainFirst.Validation.HomotopyCompositionResidual
  JainFirst.Unconditional.ContinuationPreglueResidual

local notation "Fres" d:max c:max T:max Y:max => weightedPhysical δ
  (physicalResidual incl (translatedData (Family.family (K d)) (Family.family (K (!d)))
    (a d) (a (!d)) T c) Y)


/-- For any one choice of moving frames, all estimates refer to the identical
preglues and the identical parameters. The construction of such a choice is
`moving_selection_exists`. -/
theorem selected_moving_composition_frames
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (he : edge ∉ s) (c : Λ × Λ) (d : Bool)
    (windows : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W windows s b)
    (hreg : ∀ e : Bool, Reg e)
    (u : MovingSelection hQ W s p b K a δ d c) :
    ∃ r > (0 : ℝ), ∃ L ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ T₀ ≥ (3 : ℝ),
      ∀ (j : Pairs d) (T : ℝ), T₀ ≤ T → ∃ h : (u j).start ≤ T,
        r ≤ ((u j).equation T h).tube.radius ∧
        (∀ q, ‖((u j).coefficients.frameFeature (((u j).equation T h).features q)).2.2‖ ≤ L) ∧
        (∀ z ∈ S₀,
          ‖fderivWithin ℝ (stripMap ((u j).matrix T)) S₀ z‖ ≤ L ∧
          ‖fderivWithin ℝ (stripMap ((u j).equation T h).features) S₀ z‖ ≤ L) ∧
        ContMDiffOn 𝓘(ℝ,Point) Model ∞ (stripMap ((u j).preglue T)) JainFirst.Floer.closedStrip ∧
        (∀ q, (u j).preglue T (q,chordStart) ∈ (RoundTrack d) T q) ∧ (∀ q, (u j).preglue T (q,chordFinish) ∈ High) ∧
        (∀ t, (u j).preglue T (chordStart,t) = j.2.1.val t ∧ (u j).preglue T (chordFinish,t) = j.2.2.1.val t) ∧
        (∀ z ∈ JainFirst.Floer.closedStrip, z.1 ≤ -1 →
          stripMap ((u j).preglue T) z = stripMap j.2.2.2.1.val.map (z+(T,0))) ∧
        (∀ z ∈ JainFirst.Floer.closedStrip, 1 ≤ z.1 →
          stripMap ((u j).preglue T) z = stripMap j.2.2.2.2.val.map (z-(T,0))) ∧
        ∃ hf : MemLp (Fres d c T ((u j).preglue T)) 4 ν,
          ‖hf.toLp (Fres d c T ((u j).preglue T))‖ ≤ C * Real.exp (-(κ * T)) := by
  have hfinite : Finite (Pairs d) :=
    finite_rigidPairs hQ W s p b K a δ ordinaryAxes H aL hPacket hδ he d windows hStage hreg
  obtain ⟨r,hr,L,hL,S,hS,hb⟩ := MovingSelection.common u
  obtain ⟨κ,hκ,C,hC,t,_,hg⟩ := selected_moving_composition hQ W s p b K a δ
    ordinaryAxes H aL hPacket hδ hδ₁ he c d windows hStage hreg
    (fun j ↦ (u j).preglue) (MovingSelection.splices u)
  refine ⟨r,hr,L,hL,κ,hκ,C,hC,max S t,hS.trans (le_max_left _ _),?_⟩
  intro j T hT
  obtain ⟨hr',hL',hs⟩ := hb j
  have h := hs.trans ((le_max_left S t).trans hT)
  obtain ⟨ht,hf,hj⟩ := (u j).at_length hr' hL' T h
  exact ⟨h,ht,hf,hj,hg j T ((le_max_right S t).trans hT)⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
