module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.Stratum
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Reduction

/-!
# Audit of package R' (agent `frr`)

One enforced axiom guard per declaration of `Residual/Stratum.lean` (standard three axioms only), and `example`s
showing that the frozen statement `ActiveResidualRegular G φ` (`FalseEnd/Interfaces.lean:298`) is proved with no
further hypothesis, and that the false-end action and its retained form now follow from package C'
(`ActiveJointCentersExist`) alone.
-/

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.chordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.chordEquiv

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.regularChordStratum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.regularChordStratum

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.activeResidualRegular_of_weightedReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.activeResidualRegular_of_weightedReadout

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeResidualRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeResidualRegular

section Examples

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- The frozen package R', with no hypothesis. -/
example : ActiveResidualRegular G φ := activeResidualRegular G φ

/-- The false-end action from package C' alone. -/
example (hC : ActiveJointCentersExist G φ) : FalseEndResidualRegularity G φ edge hR :=
  falseEndResidualRegularity_of_centres_residual G φ edge hR hC (activeResidualRegular G φ)

/-- The retained form from package C' alone. -/
example (hC : ActiveJointCentersExist G φ) : RetainedFalseEndRegularity G φ edge hR :=
  retainedFalseEndRegularity_of_centres_residual G φ edge hR hC (activeResidualRegular G φ)

end Examples

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
