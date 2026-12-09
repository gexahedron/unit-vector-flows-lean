module

public import JainFirst.Native.StripActualPhaseQuotient
import all JainFirst.Analysis.ContinuousActionPhase
import all JainFirst.Native.StripActualPhaseQuotient
import Lean

/-! Exhaustive dependency audit for phases and local native quotient charts. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Analysis.ContinuousActionPhase,
    `JainFirst.Native.StripActualPhaseQuotient]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native phase module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Native phase audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual native strip phase quotient audit passed for {names.size} declarations."

/-- info: 'JainFirst.Analysis.exists_continuous_action_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_continuous_action_phase

/-- info: 'JainFirst.NativeInterface.V2.exists_actualStripPhaseQuotientChart_atEveryOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_actualStripPhaseQuotientChart_atEveryOrbit
