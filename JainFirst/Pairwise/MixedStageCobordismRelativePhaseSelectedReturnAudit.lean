module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseSelectedReturn
import JainFirst.Pairwise.MixedStageCobordismRelativeActualPhaseAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseSelectedReturn
import Lean

/-! The selected exact original chart phase and short return jointly
with the actual phase and uniform signed derivative audit. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseSelectedReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseSelectedReturn

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mod := `JainFirst.Pairwise.MixedStageCobordismRelativePhaseSelectedReturn
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == mod then acc.push name else acc
  if names.isEmpty then
    throwError m!"Actual selected phase short-return audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual selected phase short-return audit passed for {names.size} declarations."
