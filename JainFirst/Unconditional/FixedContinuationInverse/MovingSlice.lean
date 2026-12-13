module
public import JainFirst.Unconditional.FixedContinuationInverse.Attachment
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract

/-! The two moving phase comparisons identify the original tubes on the entire test window. -/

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

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (Plane × Plane)) × (D → Plane))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

theorem NegativeMovingPhase.aligned_slice
    {input : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper input x.val}
    {u : Strip P x y}
    {T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u}
    (F : NegativeMovingPhase T) (hδ : 0 ≤ δ)
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ) :
    AlignedSlice (side := false) (T := T.toBreakingFrameFamily)
      (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative) := by
  intro R hR
  change F.neck ≤ R at hR
  refine ⟨F.alignment ⟨R,hR⟩,rfl,?_⟩
  intro z hz v hv
  change z ∈ componentPhaseWindow F.phase.width at hz
  have hlarge := F.window_neck.trans hR
  have h := negative_moving_end_tube_comparison T hNatural R F.neck
    (F.start_le.trans hR) F.start_le F.phase.anchor z
    (Ioo_subset_Icc_self F.phase.anchor_mem.2) (Ioo_subset_Icc_self hz.2)
    (componentPhaseWindow_negative_plateau hlarge F.phase.anchor_mem).2
    (componentPhaseWindow_negative_plateau F.window_neck F.phase.anchor_mem).2
    (componentPhaseWindow_negative_plateau hlarge hz).2
    (componentPhaseWindow_negative_plateau F.window_neck hz).2 v hv
  rw [← negativeEndPoint_eq_sub,← negativeEndPoint_eq_sub] at h
  exact h

theorem PositiveMovingPhase.aligned_slice
    {output : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper x.val output}
    {u : Strip P y x}
    {T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u}
    (F : PositiveMovingPhase T) (hδ : 0 ≤ δ)
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ) :
    AlignedSlice (side := true) (T := T.toBreakingFrameFamily)
      (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative) := by
  intro R hR
  change F.neck ≤ R at hR
  refine ⟨F.alignment ⟨R,hR⟩,rfl,?_⟩
  intro z hz v hv
  change z ∈ componentPhaseWindow F.phase.width at hz
  have hlarge := F.window_neck.trans hR
  have h := positive_moving_end_tube_comparison T hNatural R F.neck
    (F.start_le.trans hR) F.start_le F.phase.anchor z
    (Ioo_subset_Icc_self F.phase.anchor_mem.2) (Ioo_subset_Icc_self hz.2)
    (componentPhaseWindow_positive_plateau hlarge F.phase.anchor_mem).2
    (componentPhaseWindow_positive_plateau F.window_neck F.phase.anchor_mem).2
    (componentPhaseWindow_positive_plateau hlarge hz).2
    (componentPhaseWindow_positive_plateau F.window_neck hz).2 v hv
  rw [← positiveEndPoint_eq_sub,← positiveEndPoint_eq_sub] at h
  exact h

end JainFirst.Unconditional.ContinuationPhysicalPhase
