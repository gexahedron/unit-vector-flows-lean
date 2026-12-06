module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Interfaces

/-!
# Audit of the frozen neck-continuity statements

Statements only: no theorem is proved in `Interfaces.lean`. The guards record that the frozen
definitions use only the three standard axioms (through the analysis they mention) and no `sorryAx`.
-/

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.NeckContinuousFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NeckContinuousFrames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.ExistsNeckContinuousRetainedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExistsNeckContinuousRetainedFrames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.neckJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms neckJet

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
