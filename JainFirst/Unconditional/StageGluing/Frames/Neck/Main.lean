module

public import JainFirst.Unconditional.StageGluing.Frames.Neck.HeightMain
public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseMain

/-!
# N0a at every stage

The two frozen package statements of `Frames/Interfaces.lean`, from their height-stage halves
(`Neck/HeightMain.lean`) and base-stage halves (`Neck/BaseMain.lean`) by cases on `s = ∅`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Nonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **N0a, neck control**, every stage: on the window `|s| ≤ 1` the straightened literal preglue has
first derivative bounded uniformly in the neck length and converges uniformly to the middle chord. -/
theorem uniformPreglueNeckControl {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : UniformPreglueNeckControl G φ := by
  intro axes ε F aL P δ hw s input middle output u v a hH
  by_cases hs : s = ∅
  · exact neckControl_base G φ P hw s hs input middle output u v a hH
  · exact neckControl_height G φ P hw s hs input middle output u v a hH

/-- **N0a, fixed strips**, every stage: every strip has a certified rotation transport of its
straightened core whose true jet is bounded on the closed strip. -/
theorem fixedStripFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : FixedStripFrames G φ := by
  intro axes ε F aL P δ hw s i o w a hH
  by_cases hs : s = ∅
  · exact fixedStripFrames_base G φ P hw s hs i o w a hH
  · exact fixedStripFrames_height G φ P hw s hs i o w a hH

end JainFirst.Unconditional.StageGluing.Frames
