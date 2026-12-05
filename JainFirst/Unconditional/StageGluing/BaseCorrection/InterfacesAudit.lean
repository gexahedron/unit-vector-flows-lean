module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Interfaces

/-!
# Audit of the frozen statements of `Interfaces.lean`

Enforced axiom guards (no `sorryAx`, standard three axioms only) for every frozen statement. The guards of
`InterfacesBase.lean` and of the checked implications are at the end of `Assembly.lean`.
-/

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.SpatialTubeRealTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.SpatialTubeRealTube

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.SpatialChartIndependenceH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.SpatialChartIndependenceH

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.BaseErrorForEvery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.BaseErrorForEvery

/-! The three statements are closed propositions (no parameter is a section variable). -/

example : Prop := JainFirst.Unconditional.StageGluing.BaseCorrection.SpatialTubeRealTube

example : Prop := JainFirst.Unconditional.StageGluing.BaseCorrection.SpatialChartIndependenceH
