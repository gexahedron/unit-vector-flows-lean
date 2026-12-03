module

public import JainFirst.Pairwise.MixedStageRelativeActualRoundIndex
import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredIndexAudit
import JainFirst.Pairwise.MixedStageRelativeNativeDeterminantAudit
import JainFirst.Pairwise.MixedStageDiscClassDifferenceAudit
import all JainFirst.Pairwise.MixedStageRelativeActualRoundModelIndex
import all JainFirst.Pairwise.MixedStageRelativeActualRoundIndex
import Lean

/-! Joint audit of the actual selected proper-stage derivatives and their full signed integer. -/

/-- info: 'JainFirst.Pairwise.mixedStageRelative_actualRoundPlanes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageRelative_actualRoundPlanes_eq

/-- info: 'JainFirst.Pairwise.exists_mixedStageRelative_actualRoundModelIndex_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageRelative_actualRoundModelIndex_eq_native

/-- info: 'JainFirst.Pairwise.exists_mixedStageRelative_actualRoundSectionIndex_eq_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageRelative_actualRoundSectionIndex_eq_disc

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageRelativeActualRoundModelIndex,
    `JainFirst.Pairwise.MixedStageRelativeActualRoundIndex]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Selected proper-stage signed index audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Selected proper-stage signed index joint audit passed for {names.size} declarations."
