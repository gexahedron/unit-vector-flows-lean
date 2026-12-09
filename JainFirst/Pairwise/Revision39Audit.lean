module

import JainFirst.Pairwise.Revision39
import all JainFirst.Pairwise.GenericCirculation
import all JainFirst.Pairwise.GenericGraphCirculation
import all JainFirst.Pairwise.GenericLaurentEndpoint
import all JainFirst.Pairwise.MixedStageSpatialBoundaryIndex
import all JainFirst.Native.CompactDiscTrinePhysical
import all JainFirst.Native.CompactDiscTrineQuotient
import all JainFirst.Pairwise.LaurentStageCounts
import all JainFirst.Pairwise.LaurentGraphEndpoint
import all JainFirst.Pairwise.NativeVertexSwapDegrees
import all JainFirst.Pairwise.NativeVertexSwapIntegerDegrees
import Lean

/-!
# Axiom audit for every declaration in the revision 39 implementation

All implementation modules are included, together with private helpers,
definitions, structure fields and generated declarations. The command fails
if any declaration uses an axiom other than the three standard logical axioms
of Lean's classical mathematics library.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.NativeVertexSwapDegrees,
    `JainFirst.Pairwise.NativeVertexSwapIntegerDegrees,
    `JainFirst.Pairwise.GenericCirculation,
    `JainFirst.Pairwise.GenericGraphCirculation,
    `JainFirst.Pairwise.GenericLaurentEndpoint,
    `JainFirst.Pairwise.MixedStageSpatialBoundaryIndex,
    `JainFirst.Native.CompactDiscTrinePhysical,
    `JainFirst.Native.CompactDiscTrineQuotient,
    `JainFirst.Pairwise.LaurentStageCounts,
    `JainFirst.Pairwise.LaurentGraphEndpoint]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 39 module was not imported: {moduleName}"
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
    logInfo m!"REVISION39_AXIOMS {entry.compress}"
  logInfo m!"Revision 39 axiom audit passed for {names.size} declarations."
