module

public import JainFirst.Unconditional.MovingCompositionCoverage.Capture
public import JainFirst.Unconditional.MovingCompositionCoverage.Upper
public import JainFirst.Unconditional.MovingCompositionCoverage.Centre
public import JainFirst.Unconditional.MovingCompositionCoverage.Recovery
public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder
public import JainFirst.Unconditional.MovingCompositionInverse.Pair
public import JainFirst.Unconditional.MovingCompositionFrames.Retained

/-! Uniform uniqueness on the actual family of preglues, including recovered maps. -/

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

local instance coverageTailTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance coverageTailTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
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

local instance coverageTailBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance coverageTailJetProper : ProperSpace Jet := by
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

local instance coverageTailL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


open JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.MovingCompositionCoverage
  JainFirst.Pairwise.NativeSelectedContinuationSection
open Module

variable {d : Bool} {c : Λ × Λ} {j : RigidPairs hQ W s p b K a δ d}
  (Z : MovingFrames hQ W s p b K a δ d c j)


open JainFirst.Unconditional.ContinuationSmoothRecovery
  JainFirst.Native.StripAnalysis

namespace MovingFrames

variable {hQ W s p b K a δ} {j : RigidPairs hQ W s p b K a δ d}
  (u : MovingFrames hQ W s p b K a δ d c j)

/-- A state of the chosen family with the physical readout at the original length. -/
def Captures (B r η ρ T : ℝ) (hT : u.start ≤ T)
    (x : StripW1p δ (u.equation T hT).planes 4) : Prop :=
  let S := u.equation T hT
  SmallCorrection S B r η x ∧
  RecoveredMap (I := Model) ((RoundTrack d) T) (fun _ ↦ High)
    j.2.2.1.val j.2.1.val (S.tube.map x) ∧
  ∀ v : ContinuationStrip (Problem d c T) ((RoundTrack d) T)
    (fun _ ↦ High) j.2.2.1.val j.2.1.val,
    dist v.map (u.preglue T) < ρ → S.tube.map x = v.map

/-- All estimates and the uniqueness neighbourhood use the very same frame.
There is no uniform bound on the weighted difference among the premises. -/
theorem late_capture
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (hδ : 0 < δ) (he : edge ∉ s)
    {B : ℝ} (hB : 0 < B)
    (hinv : ∀ᶠ T in atTop, ∃ hT : u.start ≤ T, u.InverseAt B T hT)
    (hsmall : ∀ b₀ > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∀ hT : u.start ≤ T,
      ‖(u.equation T hT).sectionMap 0‖ ≤ b₀) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ∃ (hT : u.start ≤ T) (x : StripW1p δ (u.equation T hT).planes 4),
        u.Captures B r η ρ T hT x := by
  obtain ⟨l,hl,hl',hl₀⟩ := MovingFrames.lower_trace hQ W s p b K a δ u
  obtain ⟨m,hm,_,hm₀⟩ := MovingFrames.upper_trace hQ W s p b K a δ u
  have hIso := JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry DartR
  obtain ⟨ρ,hρ,r,hr,η,hη,hcap⟩ := uniform_capture
    (form := NativeCylindricalEdgeFirst.edgeForm DartR)
    u.coefficients δ hδ.le hIso (lt_min hl hm) ((min_le_left l m).trans hl')
    (composition_actual_frame WB u.readout) hB
  have hj := MovingFrames.outer_jets hQ W s p b K a δ u ordinaryAxes H aL hPacket he
  refine ⟨r, hr, η, hη, ρ, hρ, ?_⟩
  have hpos : 0 < 2 * B := by positivity
  filter_upwards [hinv,hj,hsmall (r / (2 * B)) (div_pos hr hpos)] with T hi hj' hsm
  obtain ⟨hT,e,hder,hbound⟩ := hi
  obtain ⟨x,hx,hnear⟩ := hcap (u.equation T hT) e hder hbound
    ((le_div_iff₀' hpos).mp (hsm hT))
    (fun y w hw ↦ hl₀ T hT y w (ball_subset_ball (min_le_left l m) hw))
    (fun y w hw ↦ hm₀ T hT y w (ball_subset_ball (min_le_right l m) hw))
  exact ⟨hT, x, hx, MovingFrames.recovery hQ W s p b K a δ u hδ.le hT hx.1 hx.2.1,
    fun v ↦ hnear v (hj' v)⟩

end MovingFrames

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
