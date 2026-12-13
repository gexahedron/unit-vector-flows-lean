module
public import JainFirst.Unconditional.FixedContinuationInverse.Attachment
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract

/-! The two compact phase comparisons identify the original tubes on the entire test window. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

attribute [local instance] assemblyJetProper
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck


variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

theorem NegativeCompactPhase.aligned_slice
    {input : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper input x.val}
    {u : Strip P x y}
    {T : NegativeCompactFrames lowerBrane upperBrane δ C w u}
    (F : NegativeCompactPhase T) (hδ : 0 ≤ δ)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ) :
    AlignedSlice (side := false) (T := T.toBreakingFrameFamily)
      (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative) := by
  intro R hR
  change F.neck ≤ R at hR
  refine ⟨F.comparison ⟨R,hR⟩,rfl,?_⟩
  intro z hz v hv
  change z ∈ componentPhaseWindow F.phase.width at hz
  have hlarge := F.width_neck.trans hR
  have h := negative_end_tube_comparison T hNatural R F.neck
    (F.start_le.trans hR) F.start_le F.phase.anchor z
    (Ioo_subset_Icc_self F.phase.anchor_mem.2) (Ioo_subset_Icc_self hz.2)
    (componentPhaseWindow_negative_plateau hlarge F.phase.anchor_mem).2
    (componentPhaseWindow_negative_plateau F.width_neck F.phase.anchor_mem).2
    (componentPhaseWindow_negative_plateau hlarge hz).2
    (componentPhaseWindow_negative_plateau F.width_neck hz).2 v hv
  rw [← negativeEndPoint_eq_sub,← negativeEndPoint_eq_sub] at h
  exact h

theorem PositiveCompactPhase.aligned_slice
    {output : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper x.val output}
    {u : Strip P y x}
    {T : PositiveCompactFrames lowerBrane upperBrane δ C w u}
    (F : PositiveCompactPhase T) (hδ : 0 ≤ δ)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ) :
    AlignedSlice (side := true) (T := T.toBreakingFrameFamily)
      (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative) := by
  intro R hR
  change F.neck ≤ R at hR
  refine ⟨F.comparison ⟨R,hR⟩,rfl,?_⟩
  intro z hz v hv
  change z ∈ componentPhaseWindow F.phase.width at hz
  have hlarge := F.width_neck.trans hR
  have h := positive_end_tube_comparison T hNatural R F.neck
    (F.start_le.trans hR) F.start_le F.phase.anchor z
    (Ioo_subset_Icc_self F.phase.anchor_mem.2) (Ioo_subset_Icc_self hz.2)
    (componentPhaseWindow_positive_plateau hlarge F.phase.anchor_mem).2
    (componentPhaseWindow_positive_plateau F.width_neck F.phase.anchor_mem).2
    (componentPhaseWindow_positive_plateau hlarge hz).2
    (componentPhaseWindow_positive_plateau F.width_neck hz).2 v hv
  rw [← positiveEndPoint_eq_sub,← positiveEndPoint_eq_sub] at h
  exact h

end JainFirst.Unconditional.ContinuationPhysicalPhase
