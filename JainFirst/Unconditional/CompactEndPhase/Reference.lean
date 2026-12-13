module
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.CompactEndFrames.Family
public import JainFirst.Unconditional.CompactEndFrames.Sections
public import JainFirst.Unconditional.CompactEndFrames.Pieces
public import JainFirst.Unconditional.CompactEndFrames.Translate
public import JainFirst.Unconditional.CompactCompositionFrames.Trace

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! One normalized physical test is chosen on the actual autonomous component. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndPhase
open JainFirst.Unconditional.CompactEndFrames
  JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option maxRecDepth 4096
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactPhaseReferenceFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactCompositionFrames (AmbientFlow Transports)
open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel D

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper}
  {e : Breaking R} {δ : ℝ} (W : Family m e δ)


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

structure FixedTest where
  neck : ℝ
  start_le : W.start ≤ neck
  reference : OriginalReferencePhase e.orbit (W.equation neck start_le).tube (e.phaseShift neck)
  large : 2 * (reference.width + 1) ≤ neck
  late : ∀ L ≥ neck, ∀ z ∈ componentPhaseWindow reference.width,
    stripMap (e.preglue m L) (z - (e.phaseShift L,0)) = stripMap e.orbit.map z

theorem fixed_test (hu : e.orbit.Nonstationary) : Nonempty (FixedTest W) := by
  obtain ⟨B,hB,z,hz,hn⟩ := exists_nonstationary_component_phase_window e.orbit hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 (e.late_component m B)
  let L := max W.start (max N (2*(B+1)))
  have hL : W.start ≤ L := le_max_left _ _
  have hnL : N ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hbL : 2*(B+1) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  let S := (W.equation L hL).tube
  let a := e.phaseShift L
  have hc : ∀ q ∈ componentPhaseWindow B, stripMap (S.map 0) (q - (a,0)) =
      stripMap e.orbit.map q := by
    intro q hq
    unfold S
    rw [(W.equation L hL).centre_map]
    exact hN L hnL q hq
  have he : (fun q : Point ↦ (q.1 + -a,q.2)) = (fun q ↦ q - (a,0)) := by
    funext ⟨s,t⟩
    exact Prod.ext (sub_eq_add_neg s a).symm (sub_zero t).symm
  have hc' : ∀ q ∈ componentPhaseWindow B, stripMap (S.map 0) (q.1 + -a,q.2) =
      stripMap e.orbit.map q := by
    intro q hq
    rw [show (q.1 + -a,q.2) = q - (a,0) from congrFun he q]
    exact hc q hq
  obtain ⟨T,hs,_,hunit,hsm,_⟩ :=
    exists_smooth_normalized_shifted_reference_component_test S J e.orbit (-a)
      (isOpen_componentPhaseWindow B) (componentPhaseWindow_subset_openStrip B) hc' hz hn
  obtain ⟨χ,hχ,hgr⟩ := exists_augmentedTubeChart S
  let P : OriginalReferencePhase e.orbit S a := {
    width := B
    width_pos := hB
    anchor := z
    anchor_mem := hz
    test := T
    test_support := hs
    chart := χ
    chart_source := hχ
    chart_graph := hgr
    centre := hc
    normalized := by
      convert hunit using 1
      apply integral_congr_ae
      filter_upwards with q
      rw [show (q.1 + -a,q.2) = q - (a,0) from congrFun he q]
    physical_covector_smooth := by rw [he] at hsm; exact hsm }
  exact ⟨⟨L,hL,P,hbL,fun K hK ↦ hN K (hnL.trans hK)⟩⟩

end JainFirst.Unconditional.CompactEndPhase
