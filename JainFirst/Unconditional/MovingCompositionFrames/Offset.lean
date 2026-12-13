module

public import JainFirst.Unconditional.MovingCompositionFrames.Application
public import JainFirst.Validation.CompositionSameFrameOffset

/-!
The completed zero-state residual estimate on one already supplied
MovingSelection. No restoration, chart, family or relative parameter is chosen
by this estimate. The ambient residual and weight are the originals.
-/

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
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 14000000

local notation "Point" => (ℝ × ℝ)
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
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (DartR → Vec3))
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R2 × R2)) × (DartR → R2))
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "F" => (Clock × (ℝ × (ℝ × Base)))

local instance movingOffsetConsumerTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingOffsetConsumerTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "Jet" => (F × (Point →L[ℝ] F))

local instance movingOffsetConsumerBaseFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxSize 1024 in
local instance movingOffsetConsumerJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
variable (K : ∀ d : Bool, Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s axes (retainedData hQ W p s b) d)
    (a : Bool → HilbertParameters) (δ : ℝ)
local notation "Pairs" d:max => RigidPairs hQ W s p b K a δ d
local notation "Reg" d:max => SelectedMovingFamilyRegularWithGeometry hQ W s p b (K d) δ (a d)

local instance movingOffsetConsumerL4 : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Transfer the existing ambient estimate to the completed zero-state
residual on the literal supplied moving selection. After a finite uniform
bound on the comparison constants, the same exponent and threshold work. -/
theorem selected_moving_composition_sameFrame_offset
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (hδ : 0 < δ) (hδ₁ : δ < 1) (he : edge ∉ s) (c : Λ × Λ) (d : Bool)
    (windows : RetainedSelectionWindows hQ W p δ)
    (hStage : SelectedStageParameterRegular hQ W windows s b)
    (hreg : ∀ e : Bool, Reg e)
    (u : MovingSelection hQ W s p b K a δ d c) :
    ∃ κ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ T₀ ≥ (3 : ℝ),
      ∀ (j : Pairs d) (T : ℝ), T₀ ≤ T →
        (u j).start ≤ T ∧ ∀ h : (u j).start ≤ T,
          ‖((u j).equation T h).sectionMap 0‖ ≤ C * Real.exp (-(κ * T)) := by
  classical
  letI : Finite (Pairs d) :=
    finite_rigidPairs hQ W s p b K a δ ordinaryAxes H aL hPacket hδ he d windows hStage hreg
  have hEach (j : Pairs d) :=
    JainFirst.Validation.CompositionSameFrameOffset.exists_sameFrame_offset_le_weightedPhysical
      (form := NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)) (u j).coefficients
  let B (j : Pairs d) : ℝ := (hEach j).choose
  have hUpper : ∀ᶠ B₀ : ℝ in atTop, ∀ j : Pairs d, B j ≤ B₀ :=
    eventually_all.mpr fun j ↦ eventually_ge_atTop (B j)
  obtain ⟨B₀, hB₀, hMax⟩ := ((eventually_ge_atTop (0 : ℝ)).and hUpper).exists
  obtain ⟨_, _, _, _, κ, hκ, C, hC, T₀, hT₀, hAmbient⟩ :=
    selected_moving_composition_frames hQ W s p b K a δ
      ordinaryAxes H aL hPacket hδ hδ₁ he c d windows hStage hreg u
  refine ⟨κ, hκ, B₀ * C, mul_nonneg hB₀ hC, T₀, hT₀, ?_⟩
  intro j T hT
  obtain ⟨hLate, _, _, _, _, _, _, _, _, _, hf, hPhysical⟩ := hAmbient j T hT
  refine ⟨hLate, ?_⟩
  intro h
  have hj := (hEach j).choose_spec.2 ((u j).equation T h) hf hPhysical
  exact hj.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hMax j) hC) (Real.exp_nonneg _))

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition_sameFrame_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition_sameFrame_offset
