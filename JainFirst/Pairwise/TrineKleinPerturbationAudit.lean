module

import all JainFirst.Native.NativeKleinCayleyFields
import all JainFirst.Native.NativeKleinCayleyCompatibility
import all JainFirst.Native.NativeKleinCayleyFamily
import all JainFirst.Native.NativeKleinLocalizedFields
import all JainFirst.Pairwise.TrineKleinPerturbations
import all JainFirst.Pairwise.TrineKleinPerturbationWindow
import all JainFirst.Pairwise.TrineKleinParameterDerivative
import Lean

/-!
# Axiom audit for native four-companion perturbations

Every declaration in the seven implementation modules is checked, including
private helpers, structure fields, and generated declarations. Only the
three standard classical logical axioms are permitted.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Native.NativeKleinCayleyFields,
    `JainFirst.Native.NativeKleinCayleyCompatibility,
    `JainFirst.Native.NativeKleinCayleyFamily,
    `JainFirst.Native.NativeKleinLocalizedFields,
    `JainFirst.Pairwise.TrineKleinPerturbations,
    `JainFirst.Pairwise.TrineKleinPerturbationWindow,
    `JainFirst.Pairwise.TrineKleinParameterDerivative]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Symmetric perturbation module was not imported: {moduleName}"
  for name in names do
    let some idx := env.getModuleIdxFor? name | throwError m!"Missing module: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"KLEIN_PERTURBATION_AXIOMS {entry.compress}"
  logInfo m!"Native four-companion axiom audit passed for {names.size} declarations."
