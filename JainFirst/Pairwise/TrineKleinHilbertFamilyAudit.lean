module

import all JainFirst.Pairwise.TrineKleinHilbertFamily
import Lean

/-! Exhaustive axiom audit for the symmetric family on the original Hilbert space. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineKleinHilbertFamily
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Symmetric Hilbert-family module was not imported: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson moduleName.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"KLEIN_HILBERT_AXIOMS {entry.compress}"
  logInfo m!"Native symmetric Hilbert-family audit passed for {names.size} declarations."
