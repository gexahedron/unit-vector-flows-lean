module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Assembly

/-!
# Audit of the retained-family reduction of `uniform-right-inverse--proper-stage`

Enforced three-axiom checks for every proved theorem of `Retained/Assembly.lean`, and `example`s
showing the shape of the assembly (no hypothesis beyond the named package statements).
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.exists_neckChart_invertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_neckChart_invertible

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.NeckChart.exists_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NeckChart.exists_rightInverse

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.exists_cutoffComparison_of_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_cutoffComparison_of_patches

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.exists_retainedRightInverse_of_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedRightInverse_of_patches

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.retainedUniformRightInverse_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedUniformRightInverse_of_packages

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.retainedUniformRightInverse_of_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedUniformRightInverse_of_readback

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.uniformRightInverseProperStage_of_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformRightInverseProperStage_of_retained

/-- The action on the retained family follows from the four package statements X, D, B, C2 and
nothing else. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hX : ExteriorModelsExist G φ)
    (hD : ExteriorModelInverses G φ) (hB : ExteriorComparison G φ)
    (hC : MiddleComparison G φ) : RetainedUniformRightInverse G φ :=
  retainedUniformRightInverse_of_packages G φ hX hD hB hC

/-- The action on the retained family is at least as strong as the survey's `∃ B` form. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (h : RetainedUniformRightInverse G φ) :
    UniformRightInverseProperStage G φ :=
  uniformRightInverseProperStage_of_retained G φ h

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
