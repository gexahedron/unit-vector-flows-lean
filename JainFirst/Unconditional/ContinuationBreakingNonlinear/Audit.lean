module

public import JainFirst.Unconditional.ContinuationBreakingNonlinear.Core
public import JainFirst.Unconditional.ContinuationBreakingNonlinear.Classes
public import JainFirst.Unconditional.ContinuationBreakingNonlinear.Paper

/-! # Axiom checks for the lane `continuation_breaking_nonlinear`

Blueprint action `continuation-maps--breaking-nonlinear-remainder`: the final theorem is
`paperNonlinearRemainder` (Paper.lean), with the per-pair bounds `paperRemainderBounds`. Every
public declaration registered by the modules `Core`, `Classes` and `Paper` of
`JainFirst.Unconditional.ContinuationBreakingNonlinear` depends at most on `propext`,
`Classical.choice` and `Quot.sound`. Each guard records the exact message. Compiler-generated
equation and matcher declarations (`eq_`, `match_`) and private or internal declarations are
not listed; the exhaustive scan in `AuditScan` covers every constant of these modules. -/

/-! ### `JainFirst.Unconditional.ContinuationBreakingNonlinear.Core` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.constant

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.constant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.constant_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.estimate

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.radius

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.radius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.radius_pos

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingRemainderBound.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.FamilyRemainderEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.FamilyRemainderEstimate

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.FamilyRemainderEstimate.anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.FamilyRemainderEstimate.anti

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.FamilyRemainderEstimate.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.FamilyRemainderEstimate.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.exists_fixedRemainderConstants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.exists_fixedRemainderConstants

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.exists_le_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.exists_le_of_finite

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.exists_uniform_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.exists_uniform_of_finite

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.familyRemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.familyRemainderBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.familyRemainderBound_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.familyRemainderBound_constant

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.familyRemainderBound_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.familyRemainderBound_mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.familyRemainderBound_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.familyRemainderBound_radius

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.fixedRemainderConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.fixedRemainderConstant

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.fixedRemainderConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.fixedRemainderConstant_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.fixedRemainderRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.fixedRemainderRadius

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.fixedRemainderRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.fixedRemainderRadius_pos

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.framedSection_ball_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.framedSection_ball_subset_region

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.framedSection_fderiv_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.framedSection_fderiv_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.framedSection_remainder_of_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.framedSection_remainder_of_lipschitz

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.framedSection_remainder_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.framedSection_remainder_quadratic

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.instFactLeENNRealOfNat_jainFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.instFactLeENNRealOfNat_jainFirst

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeRemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeRemainderBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveRemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveRemainderBound

/-! ### `JainFirst.Unconditional.ContinuationBreakingNonlinear.Classes` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeCompactRemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeCompactRemainderBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeCompact_mono_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeCompact_mono_coefficients

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeCompact_remainderEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeCompact_remainderEstimate

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeMovingRemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeMovingRemainderBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeMoving_mono_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeMoving_mono_coefficients

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeMoving_remainderEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.negativeMoving_remainderEstimate

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveCompactRemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveCompactRemainderBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveCompact_mono_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveCompact_mono_coefficients

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveCompact_remainderEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveCompact_remainderEstimate

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveMovingRemainderBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveMovingRemainderBound

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveMoving_mono_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveMoving_mono_coefficients

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveMoving_remainderEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.positiveMoving_remainderEstimate

/-! ### `JainFirst.Unconditional.ContinuationBreakingNonlinear.Paper` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.negative

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.positive

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactRemainderBounds.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactUniformOnFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.CompactUniformOnFinite

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.negative

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.positive

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingRemainderBounds.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingUniformOnFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.MovingUniformOnFinite

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.PaperNonlinearRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.PaperNonlinearRemainder

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.PaperRemainderBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.PaperRemainderBounds

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.compactEstimateAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.compactEstimateAt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.compactEstimateAt_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.compactEstimateAt_anti

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.compactEstimateAt_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.compactEstimateAt_of_bounds

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.compactRemainderBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.compactRemainderBounds

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.compactStartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.compactStartAt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.compact_exists_uniform_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.compact_exists_uniform_of_finite

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.movingEstimateAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.movingEstimateAt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.movingEstimateAt_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.movingEstimateAt_anti

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.movingEstimateAt_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.movingEstimateAt_of_bounds

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.movingRemainderBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.movingRemainderBounds

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.movingStartAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.movingStartAt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.moving_exists_uniform_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.moving_exists_uniform_of_finite

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.paperNonlinearRemainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.paperNonlinearRemainder

/-- info: 'JainFirst.Unconditional.ContinuationBreakingNonlinear.paperRemainderBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingNonlinear.paperRemainderBounds
