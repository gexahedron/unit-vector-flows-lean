module

import JainFirst.Pairwise.Revision36
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.Pairwise.TrineRoundPotential
import all JainFirst.Pairwise.TrineHeightFlowStructure
import all JainFirst.Pairwise.TrineHeightStationaryPlanes
import all JainFirst.Pairwise.TrineHeightStationaryTube
import all JainFirst.Pairwise.TrineHeightStationaryWeight
import all JainFirst.Pairwise.TrineHeightStationaryRegularity
import all JainFirst.Pairwise.TrineHeightStationaryLocal
import all JainFirst.PaperFaithful.Pearl2.RegTrineParamFrame
import all JainFirst.PaperFaithful.Pearl2.RegTrineParamCharts
import all JainFirst.PaperFaithful.Pearl2.RegTrineParamModels
import Lean

/-!
# Axiom audit for every declaration in the revision 36 modules

The eight retained implementation modules and the three repaired existing
classification modules are included, together with their private helpers,
definitions, structure fields and generated declarations. The command fails if a declaration uses any axiom other than the
three standard logical axioms of Lean's classical mathematics library.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Native.CompactDiscWeakCompletion,
    `JainFirst.Pairwise.TrineRoundPotential,
    `JainFirst.Pairwise.TrineHeightFlowStructure,
    `JainFirst.Pairwise.TrineHeightStationaryPlanes,
    `JainFirst.Pairwise.TrineHeightStationaryTube,
    `JainFirst.Pairwise.TrineHeightStationaryWeight,
    `JainFirst.Pairwise.TrineHeightStationaryRegularity,
    `JainFirst.Pairwise.TrineHeightStationaryLocal,
    `JainFirst.PaperFaithful.Pearl2.RegTrineParamFrame,
    `JainFirst.PaperFaithful.Pearl2.RegTrineParamCharts,
    `JainFirst.PaperFaithful.Pearl2.RegTrineParamModels]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 36 module was not imported: {moduleName}"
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
    logInfo m!"REVISION36_AXIOMS {entry.compress}"
  logInfo m!"Revision 36 axiom audit passed for {names.size} declarations."
