module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.JointCenters
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Reduction

/-!
# Audit of packages J', U', C' (agent `fja`)

One enforced axiom guard per public theorem of `FalseEnd/Centres/` (standard three axioms only), and `example`s
showing that the frozen package statements `ActiveJointSectionExists` (J'), `ActiveUniversalAtVisit` (U') and
`ActiveJointCentersExist` (C') hold with no further hypothesis, and that the action `FalseEndResidualRegularity` and
its retained form follow from the remaining package R' (`ActiveResidualRegular`) alone.
-/

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.chordEquiv_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.chordEquiv_val

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.eq_of_mem_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.eq_of_mem_frozen

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeJointSectionExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeJointSectionExists

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.surjective_ambientParameterAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.surjective_ambientParameterAction

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.relativeParameterValue_eq_ambientAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.relativeParameterValue_eq_ambientAction

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.exists_cutoffAmbientParameterAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.exists_cutoffAmbientParameterAction

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.exists_cutoffWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.exists_cutoffWindow

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.surjective_joint_partials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.surjective_joint_partials

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeUniversalAtVisit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeUniversalAtVisit

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.jointSection_fredholm_onto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.jointSection_fredholm_onto

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeJointCentersExist_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeJointCentersExist_of

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeJointCentersExist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeJointCentersExist

section Examples

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

example : ActiveJointSectionExists G φ := activeJointSectionExists G φ
example : ActiveUniversalAtVisit G φ := activeUniversalAtVisit G φ
example : ActiveJointCentersExist G φ := activeJointCentersExist G φ
example (hRes : ActiveResidualRegular G φ) : FalseEndResidualRegularity G φ edge hR :=
  falseEndResidualRegularity_of_centres_residual G φ edge hR (activeJointCentersExist G φ) hRes
example (hRes : ActiveResidualRegular G φ) : RetainedFalseEndRegularity G φ edge hR :=
  retainedFalseEndRegularity_of_centres_residual G φ edge hR (activeJointCentersExist G φ) hRes

end Examples

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
