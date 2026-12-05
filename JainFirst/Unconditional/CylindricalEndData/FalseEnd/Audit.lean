module

public import JainFirst.Unconditional.CylindricalEndData.FalseEnd.Reduction

/-!
# Audit of the false-end survey modules (agent `fer`)

One enforced axiom guard per public theorem of `FalseEnd/` (standard three axioms only), and `example`s showing that
the proved package statements and the proved weight cap hold with no further hypothesis, and that the action follows
from the two remaining packages C' (`ActiveJointCentersExist`) and R' (`ActiveResidualRegular`) only.
-/

namespace JainFirst.Unconditional.CylindricalEndData.FalseEnd

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.chordStarts_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.chordStarts_transport

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.visits_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.visits_transport

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.actualRegular_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.actualRegular_transport

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseSeed

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseRange

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseFreeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseFreeRegion

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseBrane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseBrane

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseChordTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseChordTransport

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseCollars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseCollars

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseVisits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseVisits

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseFamilies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseFamilies

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeEndsRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeEndsRound

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.datumWeightCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.datumWeightCap

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.ActiveJointCenter.fderiv_fixedSpatial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.ActiveJointCenter.fderiv_fixedSpatial

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeRegularRealized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.activeRegularRealized

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.datum_strip_tail_allOrders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.datum_strip_tail_allOrders

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.datum_endDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.datum_endDecay

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.datumEndJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.datumEndJets

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndResidualRegularity_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndResidualRegularity_of_packages

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndWeightCap_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndWeightCap_of_packages

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndRegular_allStages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndRegular_allStages

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.retainedFalseEndRegularity_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.retainedFalseEndRegularity_of

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.retainedFalseEndRegularity_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.retainedFalseEndRegularity_of_packages

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndWeightCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndWeightCap

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndResidualRegularity_of_centres_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.falseEndResidualRegularity_of_centres_residual

/-- info: 'JainFirst.Unconditional.CylindricalEndData.FalseEnd.retainedFalseEndRegularity_of_centres_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms JainFirst.Unconditional.CylindricalEndData.FalseEnd.retainedFalseEndRegularity_of_centres_residual

section Examples

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

example : FalseFamilies edge hR := falseFamilies edge hR
example : FalseCollars G edge hR := falseCollars G edge hR
example : FalseVisits G edge hR := falseVisits G edge hR
example : FalseChordTransport G φ edge hR := falseChordTransport G φ edge hR
example : ActiveEndsRound G := activeEndsRound G
example : DatumWeightCap G φ := datumWeightCap G φ
example : DatumEndJets G φ := datumEndJets G φ
example : ActiveRegularRealized G φ := activeRegularRealized G φ
example : FalseEndWeightCap G φ edge hR := falseEndWeightCap G φ edge hR
example (hC : ActiveJointCentersExist G φ) (hRes : ActiveResidualRegular G φ) :
    FalseEndResidualRegularity G φ edge hR :=
  falseEndResidualRegularity_of_centres_residual G φ edge hR hC hRes
example (hC : ActiveJointCentersExist G φ) (hRes : ActiveResidualRegular G φ) :
    RetainedFalseEndRegularity G φ edge hR :=
  retainedFalseEndRegularity_of_centres_residual G φ edge hR hC hRes

end Examples

end JainFirst.Unconditional.CylindricalEndData.FalseEnd
