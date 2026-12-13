module
public import JainFirst.Unconditional.FixedContinuationInverse.Paper
public import JainFirst.Unconditional.CompactEndPhase.Reference

/-! Choose a fixed normalized reference phase in the actual translated component window. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactPhysicalInverse
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance physicalReferenceFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance physicalReferenceFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance physicalReferenceJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}





open JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Unconditional.FixedContinuationInverse

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

variable {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  {T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y}
  {P₀ : StripData form} {L₀ L₁ : Set M} {x₀ y₀ : HamiltonianChord P₀ L₀ L₁}
  {u : Strip P₀ x₀ y₀} {hδ : 0 ≤ δ} {side : Bool}

set_option quotPrecheck false
local notation "SliceAt" u:max T:max d:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) (breakingShift d) hδ

open JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Native.Slice.Block
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse

theorem reference (T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane
      input output Y)
    (u : Strip P₀ x₀ y₀) (hu : u.Nonstationary) (a : ℝ → ℝ)
    (hc : ∀ B L, T.start ≤ L → 2 * (B + 1) ≤ L → ∀ q ∈ componentPhaseWindow B,
      stripMap (Y L) (q - (a L,0)) = stripMap u.map q) :
    ∃ (L : ℝ) (hl : T.start ≤ L)
      (p : OriginalReferencePhase u (T.frames L hl).tube (a L)), 2 * (p.width + 1) ≤ L := by
  obtain ⟨B,hB,z,hz,hn⟩ := exists_nonstationary_component_phase_window u hu
  let L := max T.start (2*(B+1))
  have hl : T.start ≤ L := le_max_left _ _
  have hb : 2*(B+1) ≤ L := le_max_right _ _
  let S := (T.frames L hl).tube
  have he : (fun q : Point ↦ (q.1 + -a L,q.2)) = (fun q ↦ q - (a L,0)) := by
    funext ⟨s,t⟩
    exact Prod.ext (sub_eq_add_neg s (a L)).symm (sub_zero t).symm
  have h : ∀ q ∈ componentPhaseWindow B, stripMap (S.map 0) (q - (a L,0)) =
      stripMap u.map q := by
    intro q hq
    unfold S
    rw [(T.frames L hl).centre_map]
    exact hc B L hl hb q hq
  have hc' : ∀ q ∈ componentPhaseWindow B, stripMap (S.map 0) (q.1 + -a L,q.2) =
      stripMap u.map q := by
    intro q hq
    rw [show (q.1 + -a L,q.2) = q - (a L,0) from congrFun he q]
    exact h q hq
  obtain ⟨J,hs,_,hunit,hsm,_⟩ :=
    exists_smooth_normalized_shifted_reference_component_test S incl u (-a L)
      (isOpen_componentPhaseWindow B) (componentPhaseWindow_subset_openStrip B) hc' hz hn
  obtain ⟨χ,hχ,hgr⟩ := TrineAmbient.PhysicalPhaseSlices.exists_augmentedTubeChart S
  let p : OriginalReferencePhase u S (a L) := {
    width := B
    width_pos := hB
    anchor := z
    anchor_mem := hz
    test := J
    test_support := hs
    chart := χ
    chart_source := hχ
    chart_graph := hgr
    centre := h
    normalized := by
      convert hunit using 1
      apply integral_congr_ae
      filter_upwards with q
      rw [show (q.1 + -a L,q.2) = q - (a L,0) from congrFun he q]
    physical_covector_smooth := by rw [he] at hsm; exact hsm }
  exact ⟨L,hl,p,hb⟩

end JainFirst.Unconditional.CompactPhysicalInverse
