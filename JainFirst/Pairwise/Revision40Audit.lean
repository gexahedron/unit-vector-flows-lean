module

import JainFirst.Pairwise.Revision40
import all JainFirst.Native.StripReversalFixedEnds
import all JainFirst.Pairwise.GraphCompletedInsertion
import all JainFirst.Pairwise.LaurentCoefficientUnits
import all JainFirst.Pairwise.NativeHeightCompletedReversal
import all JainFirst.Pairwise.NativeHeightCompletedSwap
import all JainFirst.Pairwise.NativeHeightLaurentSwap
import all JainFirst.Pairwise.NativeVertexAntipodalCharacter
import all JainFirst.Pairwise.NativeVertexAntipodalDegrees
import all JainFirst.Pairwise.NativeVertexCompletedCharacter
import all JainFirst.Pairwise.NativeVertexLaurentCount
import all JainFirst.Pairwise.TrineHeightParityAcceptance
import all JainFirst.Pairwise.TrineSpatialHeightAbsoluteParity
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight
import all JainFirst.Pairwise.TrineSpatialHeightPhysicalFrames
import Lean

/-!
# Axiom audit for every declaration in the revision 40 implementation

All implementation modules are included, together with private helpers,
definitions, structure fields and generated declarations. The command fails
if any declaration uses an axiom other than the three standard logical axioms
of Lean's classical mathematics library.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Native.StripReversalFixedEnds,
    `JainFirst.Pairwise.GraphCompletedInsertion,
    `JainFirst.Pairwise.LaurentCoefficientUnits,
    `JainFirst.Pairwise.NativeHeightCompletedReversal,
    `JainFirst.Pairwise.NativeHeightCompletedSwap,
    `JainFirst.Pairwise.NativeHeightLaurentSwap,
    `JainFirst.Pairwise.NativeVertexAntipodalCharacter,
    `JainFirst.Pairwise.NativeVertexAntipodalDegrees,
    `JainFirst.Pairwise.NativeVertexCompletedCharacter,
    `JainFirst.Pairwise.NativeVertexLaurentCount,
    `JainFirst.Pairwise.TrineHeightParityAcceptance,
    `JainFirst.Pairwise.TrineSpatialHeightAbsoluteParity,
    `JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex,
    `JainFirst.Pairwise.TrineSpatialHeightCommonWeight,
    `JainFirst.Pairwise.TrineSpatialHeightPhysicalFrames]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 40 module was not imported: {moduleName}"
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
    logInfo m!"REVISION40_AXIOMS {entry.compress}"
  logInfo m!"Revision 40 axiom audit passed for {names.size} declarations."
