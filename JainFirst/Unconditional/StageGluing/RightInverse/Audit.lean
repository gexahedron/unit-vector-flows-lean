module

public import JainFirst.Unconditional.StageGluing.RightInverse.Frames

/-!
# Audit of the right-inverse survey modules

Enforced axiom checks for every public theorem of `Assembly.lean` and `Frames.lean`. The
interface statements are `def … : Prop`; the examples below record that the action follows from
the package statements with no further hypothesis.
-/

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.spliceDerivative_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.spliceDerivative_hasFDerivAt

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.spliceDerivative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.spliceDerivative_eq

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.spliceCoefficient_ds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.spliceCoefficient_ds

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.exists_rightInverse_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.exists_rightInverse_congr

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.uniformRightInverse_of_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.uniformRightInverse_of_models

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.uniformRightInverseProperStage_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.uniformRightInverseProperStage_of_packages

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.withError_of_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.withError_of_action

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.splicedComparison_of_frameData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.splicedComparison_of_frameData

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.uniformRightInverseProperStage_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.RightInverse.uniformRightInverseProperStage_of_frames

open JainFirst.Unconditional.StageGluing.RightInverse in
/-- The action follows from the two package statements, with nothing else. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : JainFirst.Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hD : ModelInversesAll G φ) (hC : SplicedComparisonAll G φ) :
    UniformRightInverseProperStage G φ :=
  uniformRightInverseProperStage_of_packages G φ hD hC
