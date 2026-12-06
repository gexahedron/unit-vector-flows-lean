module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Main

/-!
# Audit of the closing theorem of the neck-continuity campaign (coordinator)

Enforced three-axiom guards for the closing theorem and the five package theorems it rests on, and an `example` showing
that the frozen existence statement holds with no hypothesis.
-/

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.existsNeckContinuousRetainedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.existsNeckContinuousRetainedFrames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.existsNeckContinuousRetainedFrames_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.existsNeckContinuousRetainedFrames_of_packages

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.existsSplicedFormulaFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.existsSplicedFormulaFamily

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.originalConstructionContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.originalConstructionContinuous

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.splicedMatricesContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.splicedMatricesContinuous

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.splicedJetsContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.splicedJetsContinuous

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

/-- The frozen existence statement, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExistsNeckContinuousRetainedFrames G φ :=
  existsNeckContinuousRetainedFrames G φ

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
