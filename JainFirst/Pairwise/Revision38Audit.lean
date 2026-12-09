module

import JainFirst.Pairwise.Revision38
import all JainFirst.Pairwise.DiscreteLaurentCounts
import all JainFirst.Pairwise.LabelledLaurentArea
import all JainFirst.Pairwise.LaurentStageCounts
import all JainFirst.Pairwise.NativeLaurentCounts
import all JainFirst.Pairwise.LaurentGraphEndpoint
import all JainFirst.Pairwise.TrineBoundaryRotationFrames
import all JainFirst.Pairwise.TrineBoundaryFrameSigns
import all JainFirst.Native.CompactDiscTrineNonlinearCore
import all JainFirst.Native.CompactDiscTrineNonlinear
import all JainFirst.Native.CompactDiscTrineMarked
import Lean

/-!
# Axiom audit for every retained revision 38 implementation declaration

All retained implementation modules are included, together with private helpers,
definitions, structure fields and generated declarations. The command fails
if any declaration uses an axiom other than the three standard logical axioms
of Lean's classical mathematics library. The superseded sphere-end source is
omitted in favour of the current upstream geometric construction.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.DiscreteLaurentCounts,
    `JainFirst.Pairwise.LabelledLaurentArea,
    `JainFirst.Pairwise.LaurentStageCounts,
    `JainFirst.Pairwise.NativeLaurentCounts,
    `JainFirst.Pairwise.LaurentGraphEndpoint,
    `JainFirst.Pairwise.TrineBoundaryRotationFrames,
    `JainFirst.Pairwise.TrineBoundaryFrameSigns,
    `JainFirst.Native.CompactDiscTrineNonlinearCore,
    `JainFirst.Native.CompactDiscTrineNonlinear,
    `JainFirst.Native.CompactDiscTrineMarked]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 38 module was not imported: {moduleName}"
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
    logInfo m!"REVISION38_AXIOMS {entry.compress}"
  logInfo m!"Revision 38 axiom audit passed for {names.size} declarations."
