module

import all JainFirst.Pairwise.TrineKleinHilbertAmbientContinuity
import Lean

/-! Every declaration originating in the actual framed-action continuity module is
checked, including private helpers and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`JainFirst.Pairwise.TrineKleinHilbertAmbientContinuity]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Hilbert-action module was not imported: {moduleName}"
  for name in names do
    let some idx := env.getModuleIdxFor? name | throwError m!"Missing module: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"HILBERT43_CONTINUITY_AXIOMS {row.compress}"
  logInfo m!"Hilbert continuity origin audit passed for {names.size} declarations."
