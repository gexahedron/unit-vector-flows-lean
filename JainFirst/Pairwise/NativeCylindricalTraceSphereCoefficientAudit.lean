module

import all JainFirst.Pairwise.NativeCylindricalTraceCharacters
import all JainFirst.Pairwise.NativeCylindricalTraceSphereEnds
import all JainFirst.Pairwise.NativeCylindricalTraceSphereCoefficient
import Lean

/-! Audit the Revision 37 trace coefficient and its actual sphere-end restrictions. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[
    `JainFirst.Pairwise.NativeCylindricalTraceCharacters,
    `JainFirst.Pairwise.NativeCylindricalTraceSphereEnds,
    `JainFirst.Pairwise.NativeCylindricalTraceSphereCoefficient]
  unless env.contains `JainFirst.Pairwise.GraphTrace.cylindricalTraceWeight do
    throwError "The Revision 37 canonical trace weight was not imported"
  if env.contains `JainFirst.Pairwise.GraphTrace.cylindricalTraceCoefficient then
    throwError "Unexpected duplicate canonical trace coefficient"
  for mod in mods do
    unless env.header.moduleNames.contains mod do
      throwError m!"Missing trace source module: {mod}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Revision 37 trace audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Revision 37 trace axiom audit passed for {names.size} declarations."
