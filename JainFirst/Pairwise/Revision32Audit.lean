module

import JainFirst.Pairwise.Revision32
import all JainFirst.Floer.ParametricStripModuli
import all JainFirst.Floer.ParametricStripIndex
import all JainFirst.Pairwise.TrineNativeAreaRestrictions
import all JainFirst.Pairwise.TrineNativeAreaPeriods
import all JainFirst.Pairwise.TrineFirstEnergyWindow
import all JainFirst.Pairwise.VertexParametricBreakings
import all JainFirst.Pairwise.VertexParametricCount
import all JainFirst.Pairwise.PlaneHandleGlobalCover
import all JainFirst.Pairwise.PlaneHandleExteriorTopology
import all JainFirst.Pairwise.PlaneHandleOverlapProducts
import all JainFirst.Pairwise.PlaneHandleIncomingTopology
import all JainFirst.Pairwise.PlaneHandleIncomingHomology
import all JainFirst.Pairwise.PlaneHandleIncomingLiftHomology
import Lean

/-!
# Axiom audit for every declaration in the revision 32 modules

Private helpers, definitions, structure fields and generated declarations are
included. The command fails if a declaration uses any axiom other than the
three standard logical axioms of Lean's classical mathematics library.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.ParametricStripModuli,
    `JainFirst.Floer.ParametricStripIndex,
    `JainFirst.Pairwise.TrineNativeAreaRestrictions,
    `JainFirst.Pairwise.TrineNativeAreaPeriods,
    `JainFirst.Pairwise.TrineFirstEnergyWindow,
    `JainFirst.Pairwise.VertexParametricBreakings,
    `JainFirst.Pairwise.VertexParametricCount,
    `JainFirst.Pairwise.PlaneHandleGlobalCover,
    `JainFirst.Pairwise.PlaneHandleExteriorTopology,
    `JainFirst.Pairwise.PlaneHandleOverlapProducts,
    `JainFirst.Pairwise.PlaneHandleIncomingTopology,
    `JainFirst.Pairwise.PlaneHandleIncomingHomology,
    `JainFirst.Pairwise.PlaneHandleIncomingLiftHomology]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 32 module was not imported: {moduleName}"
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
    logInfo m!"REVISION32_AXIOMS {entry.compress}"
  logInfo m!"Revision 32 axiom audit passed for {names.size} declarations."
