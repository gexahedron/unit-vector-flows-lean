module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Main

/-!
# Audit of the uniform right inverse on the retained framed family

Enforced axiom checks of the action, its packages and the combined statement, and examples showing
that each is proved with no hypothesis beyond the graph data.
-/

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.retainedUniformRightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedUniformRightInverse

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.retainedInverse_and_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedInverse_and_estimate

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.exteriorModelsExist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exteriorModelsExist

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.exteriorModelInverses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exteriorModelInverses

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.exteriorComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exteriorComparison

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.zerothReadbackWithResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zerothReadbackWithResidual

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.middleComparison_of_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms middleComparison_of_readback

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : RetainedUniformRightInverse G φ :=
  retainedUniformRightInverse G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : UniformRightInverseProperStage G φ :=
  uniformRightInverseProperStage_of_retained G φ (retainedUniformRightInverse G φ)

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
