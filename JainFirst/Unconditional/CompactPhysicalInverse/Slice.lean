module
public import JainFirst.Unconditional.FixedContinuationInverse.Paper
public import JainFirst.Unconditional.CompactEndPhase.Reference
public import JainFirst.Unconditional.CompactPhysicalInverse.Reference

/-! An exact exterior tube gives a phase slice with the identity as comparison on translated fibres. -/

@[expose] public noncomputable section

open JainFirst.Native.StripAnalysis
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

local instance physicalSliceFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance physicalSliceFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance physicalSliceJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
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


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

theorem aligned_physical
    (T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y)
    (u : Strip P₀ x₀ y₀) (hu : u.Nonstationary) (side : Bool) (hδ : 0 ≤ δ)
    (hNative : HasOriginalNativeGauges (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ)
    (hc : ∀ B L, T.start ≤ L → 2 * (B + 1) ≤ L → ∀ q ∈ componentPhaseWindow B,
      stripMap (Y L) (q - (breakingShift side L,0)) = stripMap u.map q)
    (ht : ∀ (B L S : ℝ) (hl : T.start ≤ L) (hs : T.start ≤ S),
      2 * (B + 1) ≤ L → 2 * (B + 1) ≤ S → ∀ q ∈ componentPhaseWindow B,
      ∀ a ∈ ball (0 : E) (T.frames L hl).tube.radius,
        (T.frames S hs).tube.tube (q-(breakingShift side S,0),a) =
        (T.frames L hl).tube.tube (q-(breakingShift side L,0),a)) :
    ∃ p : SliceAt u T side hδ, AlignedSlice (side := side) (T := T) p := by
  obtain ⟨N,hN,p,hp⟩ := reference T u hu (breakingShift side) hc
  let e := LinearIsometryEquiv.refl ℝ E
  let f (R : Ici N) : StripW1p δ (T.frames R (hN.trans R.property)).planes 4 →L[ℝ] ℝ :=
    p.functional hδ (breakingShift side R) e
  have he (R : Ici N) := ht p.width R N (hN.trans R.property) hN (hp.trans R.property) hp
  have hsc : Continuous (breakingShift side) := by
    cases side
    · exact continuous_id
    · exact continuous_id.neg
  have hg : SameOriginalGaugePhaseContinuity
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ N hN f := by
    intro R₀ G hG
    let G' := G.pullbackParameters (neckRayInclusion hN) (continuous_neckRayInclusion hN) R₀
    have h' : HasLocalGaugeNativeC0
        (fun R : Ici N ↦ (T.frames R (hN.trans R.property)).tube) G' hδ :=
      HasLocalGaugeNativeC0.pullbackParameters
        (neckRayInclusion hN) (continuous_neckRayInclusion hN) R₀ G
        (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ hG
    obtain ⟨ρ,hρ,U,hU,hbase,hregion,hnative⟩ := h'
    refine ⟨ρ,hρ,U,hU,hbase,hregion,hnative,?_⟩
    exact (p.continuous_pulled_functional G' hδ (fun q ↦ breakingShift side q.val.val)
      (hsc.comp (continuous_subtype_val.comp continuous_subtype_val)) (fun _ ↦ e)
      continuous_const).continuousOn
  let P : SliceAt u T side hδ := {
    neck := N
    start_le := hN
    reference := p
    covector_smooth := p.physical_covector_smooth
    covector_compact := p.covector_compact_interior
    covector_normalized := p.covector_normalized
    domain_open := p.domain_open
    phase_continuous := p.phase_continuous
    component_mem := p.centre_mem
    component_zero := p.phase_zero
    functional := f
    functional_nonzero := fun R ↦ p.functional_nonzero hδ (breakingShift side R) e
    functional_surjective := fun R ↦ p.functional_surjective hδ (breakingShift side R) e
    kernel_closed_codim_one := fun R ↦ p.kernel_closed_codim_one hδ (breakingShift side R) e
    whole_region_pullback := fun R x hx ↦ p.pullback hδ (T.frames R (hN.trans R.property)).tube
      (breakingShift side R) e ((T.frames R (hN.trans R.property)).tube_radius.trans
        (T.frames N hN).tube_radius.symm) (he R) x hx
    native_gauges := hNative
    same_gauge_continuity := hg }
  exact ⟨P,fun L hL ↦ ⟨e,rfl,he ⟨L,hL⟩⟩⟩

end JainFirst.Unconditional.CompactPhysicalInverse
