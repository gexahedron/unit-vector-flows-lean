module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Assembly
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Adapter
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Realized
public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.DatumJets

/-!
# Reduction of the false-end action to the two copied analytic packages (agent `fer`)

With the proved short packages (I `falseFamilies`, FC `falseCollars`, FV `falseVisits`, AR `activeEndsRound`,
W' `datumWeightCap`, E' `datumEndJets`, X `activeRegularRealized`, T `falseChordTransport`):

* `falseEndWeightCap : FalseEndWeightCap …` — **proved, no hypothesis** (the false part of the weight cap);
* `falseEndResidualRegularity_of_centres_residual`: `ActiveJointCentersExist` (C') and `ActiveResidualRegular` (R')
  imply the action `FalseEndResidualRegularity`;
* `retainedFalseEndRegularity_of_centres_residual`: the same at the retained collar of `retainedEscapeCollar`.

**Not closed**: C' and R' are the packages `jointCentersExist`, `residualRegular` of `mixed-regularity` over
`ActiveHeightFamily` at every stage; they are not proved here.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- **The false part of the weight cap, proved.** -/
theorem falseEndWeightCap : FalseEndWeightCap G φ edge hR :=
  falseEndWeightCap_of_packages G φ edge hR (datumWeightCap G φ) (falseFamilies edge hR)
    (falseCollars G edge hR) (activeEndsRound G)

/-- **The action from the two remaining packages** C' and R'. -/
theorem falseEndResidualRegularity_of_centres_residual (hC : ActiveJointCentersExist G φ)
    (hRes : ActiveResidualRegular G φ) : FalseEndResidualRegularity G φ edge hR :=
  falseEndResidualRegularity_of_packages G φ edge hR (falseFamilies edge hR) (falseCollars G edge hR)
    (falseVisits G edge hR) (activeEndsRound G) (datumEndJets G φ) hC hRes (activeRegularRealized G φ)
    (falseChordTransport G φ edge hR)

/-- **The retained form from the two remaining packages.** -/
theorem retainedFalseEndRegularity_of_centres_residual (hC : ActiveJointCentersExist G φ)
    (hRes : ActiveResidualRegular G φ) : RetainedFalseEndRegularity G φ edge hR :=
  retainedFalseEndRegularity_of G φ edge hR
    (falseEndResidualRegularity_of_centres_residual G φ edge hR hC hRes) (falseEndWeightCap G φ edge hR)

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
