module

public import JainFirst.Unconditional.CollarValueUniqueness.Stage
import all JainFirst.Unconditional.CollarValueUniqueness.StageSupport
import all JainFirst.Unconditional.CollarValueUniqueness.Stage
import Lean

/-!
# Audit of the value-uniqueness modules of the ordinary all-stage family (lane `collar_value_uniqueness`, agent O)

* Every public declaration of `CollarValueUniqueness/StageSupport.lean` (16) and `CollarValueUniqueness/Stage.lean`
  (10) depends only on `propext`, `Classical.choice`, `Quot.sound` (each enforced by `#guard_msgs`).
* The final `run_cmd` is an exhaustive inventory: the public, non-internal declarations originating in the two modules
  are exactly the 26 audited below (so no public declaration escapes the guards), and every declaration originating in
  them, private and generated ones included, has its recursive axioms among the same three (and the three do occur, so
  the collection is not vacuous).
-/

/-! ## `StageSupport.lean` -/

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_spatialRemainder_le_value_of_subBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_spatialRemainder_le_value_of_subBall

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_spatialOffsetRemainder_le_value_of_subBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_spatialOffsetRemainder_le_value_of_subBall

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.tubePlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.tubePlanes

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.chartPlanes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.chartPlanes_eq

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState.eq_1

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState_val

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_chartState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_chartState

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.mem_region_chartState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.mem_region_chartState

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.sectionMap_eq_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.sectionMap_eq_equation

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.equation_eq_spatialOffsetSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.equation_eq_spatialOffsetSection

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.sectionMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.sectionMap_zero

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_le_of_zero_of_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_le_of_zero_of_value

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.tube_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.tube_of_chart

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState_retained

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.stageSupportFactFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.stageSupportFactFour

/-! ## `Stage.lean` -/

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_valueUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_valueUniqueness

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_valueUniqueness_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_valueUniqueness_slice

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_valueUniqueness_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_valueUniqueness_tube

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_slice

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_tube

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_of_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_of_packet

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_slice_of_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_slice_of_packet

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_tube_of_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_tube_of_packet

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Stage.stageFactFour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Stage.stageFactFour

/-! ## Exhaustive inventory of the two modules -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners : Array Name := #[`JainFirst.Unconditional.CollarValueUniqueness.StageSupport,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage]
  let expected : Array Name := #[
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_spatialRemainder_le_value_of_subBall,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_spatialOffsetRemainder_le_value_of_subBall,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.tubePlanes,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.chartPlanes_eq,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState.eq_1,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState_val,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_chartState,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.mem_region_chartState,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.sectionMap_eq_equation,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.equation_eq_spatialOffsetSection,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.sectionMap_zero,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.norm_le_of_zero_of_value,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.tube_of_chart,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.chartState_retained,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.stageSupportFactFour,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_valueUniqueness,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_valueUniqueness_slice,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_valueUniqueness_tube,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_slice,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_tube,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_of_packet,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_slice_of_packet,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.exists_common_valueUniqueness_tube_of_packet,
    `JainFirst.Unconditional.CollarValueUniqueness.Stage.stageFactFour]
  let mut found : Array Name := #[]
  let mut observed : Array Name := #[]
  for owner in owners do
    let some idx := env.getModuleIdx? owner | throwError m!"missing module {owner}"
    let names := env.constants.fold (init := (#[] : Array Name)) fun acc name _ ↦
      match env.getModuleIdxFor? name with
      | some i => if i == idx then acc.push name else acc
      | none => acc
    if names.isEmpty then
      throwError m!"empty inventory of {owner}"
    for name in names do
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
        unless observed.contains ax do
          observed := observed.push ax
      if !isPrivateName name && !name.isInternal then
        found := found.push name
  unless found.qsort Name.quickLt == expected.qsort Name.quickLt do
    throwError m!"public inventory mismatch: found {found.qsort Name.quickLt}, expected {expected.qsort Name.quickLt}"
  -- non-vacuity: the axiom collection did see the bodies (the three standard axioms all occur)
  unless observed.qsort Name.quickLt == allowed.qsort Name.quickLt do
    throwError m!"axiom inventory unexpectedly incomplete: {observed}"
