module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Assembly
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Retained
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Spliced
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.PreglueContinuous
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Matrices
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Jets

/-!
# Neck continuity of a retained framed family: the closing theorem (coordinator)

`existsNeckContinuousRetainedFrames : ExistsNeckContinuousRetainedFrames G φ` (frozen in `Interfaces.lean`): for every
ordinary-stage member, its weight, every stage (the base stage included) and every matching broken pair there is a
retained uniformly framed family of restored preglues that is continuous in the neck length in the sense of
`NeckContinuousFrames` — the preglue maps, the transport matrices and both alignments are continuous, and the first
strip jets converge uniformly on the closed strip.

It is the checked assembly `existsNeckContinuousRetainedFrames_of_packages` (`Assembly.lean`) applied to the four proved
packages: N2 `existsSplicedFormulaFamily` (`Spliced.lean`), N3 `originalConstructionContinuous`
(`PreglueContinuous.lean`), N4 `splicedMatricesContinuous` (`Matrices.lean`) and N5 `splicedJetsContinuous`
(`Jets.lean`).

This module does not import `Frames.Main`. The statement about the selected family is made there: `retainedFrames` is
chosen from this theorem through `retainedFramesOf` (`Retained.lean`), and `retainedFrames_neckContinuous` is its neck
continuity (`Frames/Main.lean`).
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

set_option autoImplicit false

/-- **A neck-continuous retained framed family exists** (the frozen `ExistsNeckContinuousRetainedFrames`), with no
hypothesis. -/
theorem existsNeckContinuousRetainedFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExistsNeckContinuousRetainedFrames G φ :=
  existsNeckContinuousRetainedFrames_of_packages G φ (existsSplicedFormulaFamily G φ)
    (originalConstructionContinuous G φ) (splicedMatricesContinuous G φ) (splicedJetsContinuous G φ)

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
