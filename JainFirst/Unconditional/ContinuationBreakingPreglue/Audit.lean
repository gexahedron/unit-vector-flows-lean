module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Paper

/-! # Axiom checks for the lane `continuation_breaking_preglue`

Blueprint action `continuation-maps--breaking-preglue`. Every public declaration registered by the
modules `Coordinates`, `Splice`, `Main`, `EndCoordinates`, `ClassesCompact`, `ClassesMoving` and `Paper`
of `JainFirst.Unconditional.ContinuationBreakingPreglue` depends at most on `propext`,
`Classical.choice` and `Quot.sound` (structure recursors and projections depend on none). Each guard
records the exact message. Compiler-generated auxiliary declarations and private declarations are not
listed; the exhaustive scan in `AuditScan` covers every constant of these modules. -/

/-! ### `JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_chord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_chord

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_flow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_mem_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_mem_upper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.back_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.center_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.center_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.center_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.center_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.chart

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.chord_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.chord_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.ctorIdx

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.flow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.flow_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.flow_back

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.flow_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.flow_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.flow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.flow_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.hamiltonian_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.hamiltonian_flow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.lowerPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.lowerPlane

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.lower_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.lower_image

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk.inj

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk.injEq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.mk.sizeOf_spec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.noConfusion

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.noConfusionType

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.straight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.straight

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.straightC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.straightC

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.straight_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.straight_lower

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.straight_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.straight_smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.stripMap_straightC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.stripMap_straightC

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.upperPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.upperPlane

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.upper_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.upper_image

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeCollarPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeCollarPoint

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.coefficients

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.lower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.lower_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.upper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeExactCollar.upper_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveCollarPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveCollarPoint

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.coefficients

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.lower_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.lower_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.upper_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveExactCollar.upper_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.chartPreglue_neck_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.chartPreglue_neck_mem

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_eq_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_eq_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_eq_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_eq_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_finish

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_finite

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_start

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_stripParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactifyStrip_stripParameter

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.continuationNativeResidual_eq_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.continuationNativeResidual_eq_of_exact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.continuationNativeResidual_eq_of_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.continuationNativeResidual_eq_of_germ

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.continuous_compactifyStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.continuous_compactifyStrip

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.eq_stripParameter_of_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.eq_stripParameter_of_mem_Ioo

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.exactOnStripData_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.exactOnStripData_mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.finiteStripParameter_stripParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.finiteStripParameter_stripParameter

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.negativeExactCollar_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.negativeExactCollar_of_fixed

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.positiveExactCollar_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.positiveExactCollar_of_fixed

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.stripParameter_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.stripParameter_strictMono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.tendsto_stripMap_atBot_of_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.tendsto_stripMap_atBot_of_face

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.tendsto_stripMap_atTop_of_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.tendsto_stripMap_atTop_of_face

/-! ### `JainFirst.Unconditional.ContinuationBreakingPreglue.Splice` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.eventually_spliceGood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.eventually_spliceGood

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeFormula

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeFormula_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeFormula_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeFormula_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeFormula_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.negativeSplice_window

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveFormula

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveFormula_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveFormula_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveFormula_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveFormula_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice_left

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice_right

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.positiveSplice_window

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.tendsto_straight_atBot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.tendsto_straight_atBot

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.tendsto_straight_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates.tendsto_straight_atTop

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.chordInterval_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.chordInterval_cases

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.stripMap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.stripMap_lower

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.stripMap_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.stripMap_upper

/-! ### `JainFirst.Unconditional.ContinuationBreakingPreglue.Main` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.at_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.at_length

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.four_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.atInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.atInput

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.atLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.atLower

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.atOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.atOutput

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.atUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.atUpper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.beyond_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.beyond_compact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.central_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.central_compact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.continuous_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.continuous_raw

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.formula

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.neck_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.neck_chart

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.off_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.off_splice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.splice_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.splice_exact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.splice_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.splice_tracks

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.at_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.at_length

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.four_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.mono

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.atInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.atInput

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.atLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.atLower

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.atOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.atOutput

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.atUpper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.atUpper

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.beyond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.beyond

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.beyond_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.beyond_compact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.casesOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.central

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.central_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.central_compact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.continuous_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.continuous_raw

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.formula

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.mk

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.neck_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.neck_chart

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.off_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.off_splice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.rec

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.recOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.recOn

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.smooth

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.splice_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.splice_exact

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.splice_tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.splice_tracks

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.exists_negativeBreakingPreglueAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.exists_negativeBreakingPreglueAt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.exists_positiveBreakingPreglueAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.exists_positiveBreakingPreglueAt

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.negativeBreakingPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.negativeBreakingPreglue

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.negativeBreakingPreglueAtLength_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.negativeBreakingPreglueAtLength_of_good

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.negativeRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.negativeRaw

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.positiveBreakingPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.positiveBreakingPreglue

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.positiveBreakingPreglueAtLength_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.positiveBreakingPreglueAtLength_of_good

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.positiveRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.positiveRaw

/-! ### `JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.chordFlowCoordinatesOfChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.chordFlowCoordinatesOfChart

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.chordFlowCoordinatesOfChart_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.chordFlowCoordinatesOfChart_flow

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_chordFlowCoordinates_of_nondegeneratePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_chordFlowCoordinates_of_nondegeneratePair

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_zeroHCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_zeroHCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.transverse_of_nondegeneratePair_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.transverse_of_nondegeneratePair_zero

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.zeroHCoordinatesOfChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.zeroHCoordinatesOfChart

/-! ### `JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesCompact` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.CompactFamilyBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.CompactFamilyBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.CompactFinalBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.CompactFinalBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.CompactPhysicalBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.CompactPhysicalBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.OrdinaryBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.OrdinaryBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.SelectedCompactBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.SelectedCompactBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactFamilyBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactFamilyBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactFinalBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactFinalBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.compactPhysicalBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.compactPhysicalBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.cylCompactCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.cylCompactCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.cylEnd_nondegeneratePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.cylEnd_nondegeneratePair

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.cylFinalCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.cylFinalCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_cylCompactCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_cylCompactCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_cylFinalCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_cylFinalCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_stageCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_stageCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.ordinaryBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.ordinaryBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.physicalEnd_of_endMembers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.physicalEnd_of_endMembers

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.selectedCompactBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.selectedCompactBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.stageCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.stageCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.stageCoordinatesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.stageCoordinatesOn

/-! ### `JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesMoving` -/

/-- info: 'JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerBrane.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerBrane.congr_simp

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.BaselineCylindricalBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.BaselineCylindricalBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.BreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.BreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.baselineCylindricalBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.baselineCylindricalBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.breakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.breakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.instIsManifoldRealProdModelWithCornersSelfSomeENatTopElemComplexVec3UnitSphereCylindricalTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.instIsManifoldRealProdModelWithCornersSelfSomeENatTopElemComplexVec3UnitSphereCylindricalTrace

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.movingCollarCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.movingCollarCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.movingNegativeExactCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.movingNegativeExactCollar

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.movingPositiveExactCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.movingPositiveExactCollar

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_movingCollarCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_movingCollarCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_movingCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.nonempty_movingCoordinates

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.track_finish_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.track_finish_eq

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.track_start_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.track_start_eq

/-- info: 'JainFirst.Unconditional.ContinuationData.movingLowerTrack.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.movingLowerTrack.congr_simp

/-! ### `JainFirst.Unconditional.ContinuationBreakingPreglue.Paper` -/

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.IncomingToOrdinaryBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.IncomingToOrdinaryBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.OrdinaryToIncomingBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.OrdinaryToIncomingBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.OrdinaryToSelectedIncomingBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.OrdinaryToSelectedIncomingBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.PaperBreakingPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.PaperBreakingPreglue

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.SelectedIncomingToOrdinaryBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.SelectedIncomingToOrdinaryBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.SelectedMovingBreakingPreglues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.SelectedMovingBreakingPreglues

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.paperBreakingPreglue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.paperBreakingPreglue

/-- info: 'JainFirst.Unconditional.ContinuationBreakingPreglue.paperEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingPreglue.paperEnd
