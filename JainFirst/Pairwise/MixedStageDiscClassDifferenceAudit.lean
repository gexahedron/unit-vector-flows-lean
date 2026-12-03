module

public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.Pairwise.MixedStageCobordismDiscClassDifference
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.Pairwise.MixedStageCobordismDiscClassDifference
import Lean

/-! Guards and full module audit for the literal mixed-strip and cobordism closed classes. -/

/-- info: 'JainFirst.Pairwise.mixedStageClosedStripDifference_val_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageClosedStripDifference_val_eq_native

/-- info: 'JainFirst.Pairwise.exists_mixedStage_discClass_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStage_discClass_difference

/-- info: 'JainFirst.Pairwise.mixedStageCobordismClosedStripDifference_zeroH_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismClosedStripDifference_zeroH_ends

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordism_discClass_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordism_discClass_difference

/-- info: 'JainFirst.Pairwise.mixedStageCobordismUpperTraceClass_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismUpperTraceClass_area

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageDiscClassDifference,
    `JainFirst.Pairwise.MixedStageCobordismDiscClassDifference]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Mixed disc-class audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Mixed-strip and fixed-cobordism disc-class audit passed for {names.size} declarations."
