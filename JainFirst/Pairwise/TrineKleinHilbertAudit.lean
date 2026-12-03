module

import all JainFirst.Native.NativeKleinHilbertDerivative
import all JainFirst.Native.NativeKleinHilbertWeighted
import all JainFirst.Pairwise.TrineKleinHilbertDerivative
import all JainFirst.Pairwise.TrineKleinHilbertSpatialCoefficients
import all JainFirst.Pairwise.TrineKleinHilbertSpatialIdentification
import all JainFirst.Pairwise.TrineKleinHilbertAmbientAction
import all JainFirst.Pairwise.TrineKleinHilbertSpatialSection
import Lean

/-! Every declaration originating in the seven Hilbert-action modules is
checked, including private helpers and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Native.NativeKleinHilbertDerivative,
    `JainFirst.Native.NativeKleinHilbertWeighted,
    `JainFirst.Pairwise.TrineKleinHilbertDerivative,
    `JainFirst.Pairwise.TrineKleinHilbertSpatialCoefficients,
    `JainFirst.Pairwise.TrineKleinHilbertSpatialIdentification,
    `JainFirst.Pairwise.TrineKleinHilbertAmbientAction,
    `JainFirst.Pairwise.TrineKleinHilbertSpatialSection]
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
    logInfo m!"HILBERT43_AXIOMS {row.compress}"
  logInfo m!"Hilbert-action origin audit passed for {names.size} declarations."
