module

import JainFirst.Pairwise.Revision35
import all JainFirst.Native.StripAnalysis.CompactChordGap
import all JainFirst.Pairwise.TrineEndpointSpectrum
import all JainFirst.Pairwise.TrineHeightData
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Pairwise.TrineHeightOrientation
import Lean

/-!
# Axiom audit for every declaration in the revision 35 modules

Private helpers, definitions, structure fields and generated declarations are
included. The command fails if a declaration uses any axiom other than the
three standard logical axioms of Lean's classical mathematics library.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Native.StripAnalysis.CompactChordGap,
    `JainFirst.Pairwise.TrineEndpointSpectrum,
    `JainFirst.Pairwise.TrineHeightData,
    `JainFirst.Pairwise.TrineHeightChords,
    `JainFirst.Pairwise.TrineHeightOrientation]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 35 module was not imported: {moduleName}"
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
    logInfo m!"REVISION35_AXIOMS {entry.compress}"
  logInfo m!"Revision 35 axiom audit passed for {names.size} declarations."
