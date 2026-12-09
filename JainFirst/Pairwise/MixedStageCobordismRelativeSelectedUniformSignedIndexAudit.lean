module

public import JainFirst.Pairwise.MixedStageCobordismRelativeSelectedUniformSignedIndex
import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndexAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativeSelectedUniformSignedIndex
import Lean

/-! A joint audit of the actual selected product branes with the signed
comparison on the original entire uniform analytic weight window. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mod := `JainFirst.Pairwise.MixedStageCobordismRelativeSelectedUniformSignedIndex
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == mod then acc.push name else acc
  if names.isEmpty then
    throwError m!"Selected uniform signed index audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Selected carrier-uniform signed index joint audit passed for {names.size} declarations."
