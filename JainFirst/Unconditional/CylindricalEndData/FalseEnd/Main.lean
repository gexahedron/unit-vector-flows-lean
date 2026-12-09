module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Reduction
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Centres.JointCenters
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Residual.Stratum

/-!
# Residual regularity of the false ends: closing theorem

Coordinator module (5 Dec 2026) joining the two re-typed analytic packages C' (`activeJointCentersExist`) and R'
(`activeResidualRegular`) with the proved reduction.

* `falseEndResidualRegularity : FalseEndResidualRegularity G φ edge hR` — at the manuscript boundary structures, for
  every height with the false endpoint nondegeneracy, every collar of the chord starts, every end family over it
  whose false members have the visits of the escape collar, and every weight with `FalseEndWeight`: for every stage
  (including `∅` and the full stage) residually many parameters make every nonstationary strip of the false end
  regular in a realized chart. A new selection inside the end family; no member of `mixed-regularity` is used.
* `falseEndWeightCap` (in `Reduction.lean`) supplies the weight hypothesis below a cap that depends on the height
  alone.

`retainedFalseEndRegularity` re-invokes the height selector through `retainedEscapeCollar`; it is a non-vacuity
corollary only and must not be used as a source of the height, collar or family.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- **Residual regularity of the false ends** (frozen statement of `Interfaces.lean`, no hypothesis). -/
theorem falseEndResidualRegularity : FalseEndResidualRegularity G φ edge hR :=
  falseEndResidualRegularity_of_centres_residual G φ edge hR (activeJointCentersExist G φ)
    (activeResidualRegular G φ)

/-- Non-vacuity corollary (re-invokes the height selector; not a source of witnesses). -/
theorem retainedFalseEndRegularity : RetainedFalseEndRegularity G φ edge hR :=
  retainedFalseEndRegularity_of_centres_residual G φ edge hR (activeJointCentersExist G φ)
    (activeResidualRegular G φ)

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndResidualRegularity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms falseEndResidualRegularity

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.retainedFalseEndRegularity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms retainedFalseEndRegularity

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndWeightCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms falseEndWeightCap

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
