module

import JainFirst.Pairwise.Revision41
import all JainFirst.Analysis.ContinuousActionPhase
import all JainFirst.Native.StripActualPhaseQuotient
import all JainFirst.Pairwise.FiniteLaurentFamilies
import all JainFirst.Pairwise.GraphNativeLaurentCount
import all JainFirst.Pairwise.NativeTorusDegreeArea
import all JainFirst.Pairwise.NativeVertexDegreeArea
import all JainFirst.Pairwise.NativeHeightDegreeSupport
import Lean

/-!
# Exhaustive axiom audit for the revision 41 implementation

Every declaration originating in the seven new implementation modules is
checked, including private helpers, definitions, fields and generated
declarations. Only Lean's three standard classical logical axioms are allowed.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Analysis.ContinuousActionPhase,
    `JainFirst.Native.StripActualPhaseQuotient,
    `JainFirst.Pairwise.FiniteLaurentFamilies,
    `JainFirst.Pairwise.GraphNativeLaurentCount,
    `JainFirst.Pairwise.NativeTorusDegreeArea,
    `JainFirst.Pairwise.NativeVertexDegreeArea,
    `JainFirst.Pairwise.NativeHeightDegreeSupport]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 41 module was not imported: {moduleName}"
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
    logInfo m!"REVISION41_AXIOMS {entry.compress}"
  logInfo m!"Revision 41 axiom audit passed for {names.size} declarations."
