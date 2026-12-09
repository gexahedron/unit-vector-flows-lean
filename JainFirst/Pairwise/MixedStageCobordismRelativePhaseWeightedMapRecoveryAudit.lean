module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedMapRecovery
import JainFirst.Pairwise.MixedStageCobordismRelativePhaseTraceReadbackAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedMapRecovery
import Lean

/-! The original completed weighted map lift jointly with its actual
geometric reverse trace, true end jets, and the same-chart phase. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseWeightedMapRecovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseWeightedMapRecovery

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mod := `JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedMapRecovery
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == mod then acc.push name else acc
  if names.isEmpty then
    throwError m!"Actual weighted recovery audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual weighted map recovery joint audit passed for {names.size} declarations."
