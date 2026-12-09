module

public import JainFirst.Unconditional.StageCollarSobolev.OrdinaryLiteralMap
public import JainFirst.Unconditional.StageCoherentCorrections.Interfaces
public import JainFirst.Unconditional.StageGluing.Recovery.General

/-! The literal coefficient state of the original coherent ordinary recovery
is regional and evaluates the very same compactified physical strip. -/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Unconditional.StageCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {S : AllStageTwistedSourceThreshold G φ hw}
  {C : AllStagePhysicalPhaseSlices G φ hw S}


/-- This is precisely the original completed coefficient state, with no
change of planes except the projection-only identification of local types. -/
noncomputable abbrev ordinaryRetainedCoefficientState
    (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : K.family.threshold ≤ R) :=
  literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val) ⟨R, (K.family.frames_start_le b).trans hR⟩
    (K.family.correction b R hR)

/-- The regional state, compactified map and smoothness concern one original
coherent recovery, including the empty stage. -/
theorem ordinaryRetainedCoefficientState_readback
    (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : K.family.threshold ≤ R) :
    (ordinaryRetainedCoefficientState K b R hR) ∈ (K.family.preglue b R hR).coefficientSection.tube.region ∧
    (K.family.nativeStrip b R hR).map = (K.family.preglue b R hR).coefficientSection.tube.map
      (ordinaryRetainedCoefficientState K b R hR) := by
  refine ⟨(literalCoefficientState_mem_region (retainedFrames G φ hw b.left.val b.right.val)
      ⟨R, (K.family.frames_start_le b).trans hR⟩ _).2 (K.correction_mem_region b R hR), ?_⟩
  exact (K.family.nativeStrip_map b R hR).trans
    (literalCoefficientState_map (retainedFrames G φ hw b.left.val b.right.val) ⟨R, (K.family.frames_start_le b).trans hR⟩ _)

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.ordinaryRetainedCoefficientState_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.ordinaryRetainedCoefficientState_readback
