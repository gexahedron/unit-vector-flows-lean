module

import JainFirst.Pairwise.Revision34
import all JainFirst.Pairwise.InvolutiveScalarCounts
import all JainFirst.Pairwise.SemilinearVertexCancellation
import all JainFirst.Pairwise.UniversalTrineCoefficients
import all JainFirst.Pairwise.UniversalVertexCounts
import all JainFirst.Pairwise.TrineEndpointLinearization
import all JainFirst.Pairwise.TrineEndpointFlow
import all JainFirst.Pairwise.TrineKleinFreeness
import all JainFirst.Pairwise.NativeCylindricalTraceComparison
import all JainFirst.Pairwise.NativeCylindricalTraceRelativeHomology
import all JainFirst.Pairwise.NativeCylindricalTraceArea
import Lean

/-!
# Axiom audit for every declaration in the revision 34 modules

Private helpers, definitions, structure fields and generated declarations are
included. The command fails if a declaration uses any axiom other than the
three standard logical axioms of Lean's classical mathematics library.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.InvolutiveScalarCounts,
    `JainFirst.Pairwise.SemilinearVertexCancellation,
    `JainFirst.Pairwise.UniversalTrineCoefficients,
    `JainFirst.Pairwise.UniversalVertexCounts,
    `JainFirst.Pairwise.TrineEndpointLinearization,
    `JainFirst.Pairwise.TrineEndpointFlow,
    `JainFirst.Pairwise.TrineKleinFreeness,
    `JainFirst.Pairwise.NativeCylindricalTraceComparison,
    `JainFirst.Pairwise.NativeCylindricalTraceRelativeHomology,
    `JainFirst.Pairwise.NativeCylindricalTraceArea]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 34 module was not imported: {moduleName}"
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
    logInfo m!"REVISION34_AXIOMS {entry.compress}"
  logInfo m!"Revision 34 axiom audit passed for {names.size} declarations."
