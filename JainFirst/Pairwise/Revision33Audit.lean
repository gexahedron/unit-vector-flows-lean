module

import JainFirst.Pairwise.Revision33
import all JainFirst.Native.StripReversalFreeness
import all JainFirst.Native.StripReversalIndexEnergy
import all JainFirst.Pairwise.TrineReversalFreeness
import all JainFirst.Pairwise.TrinePrescribedArcRegularity
import all JainFirst.Pairwise.TrineEndpointHessian
import all JainFirst.Pairwise.TrineAntipodalVaryingConfinement
import all JainFirst.Pairwise.ParityDualCounts
import all JainFirst.Pairwise.NativeParityDualCounts
import all JainFirst.Pairwise.PlaneHandleHeightBand
import all JainFirst.Pairwise.SpherePolarBandTopology
import all JainFirst.Pairwise.PlaneHandlePolarCompletion
import all JainFirst.Pairwise.PlaneHandlePolarCover
import all JainFirst.Pairwise.PlaneHandleCompletedHomology
import Lean

/-!
# Axiom audit for every declaration in the revision 33 modules

Private helpers, definitions, structure fields and generated declarations are
included. The command fails if a declaration uses any axiom other than the
three standard logical axioms of Lean's classical mathematics library.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Native.StripReversalFreeness,
    `JainFirst.Native.StripReversalIndexEnergy,
    `JainFirst.Pairwise.TrineReversalFreeness,
    `JainFirst.Pairwise.TrinePrescribedArcRegularity,
    `JainFirst.Pairwise.TrineEndpointHessian,
    `JainFirst.Pairwise.TrineAntipodalVaryingConfinement,
    `JainFirst.Pairwise.ParityDualCounts,
    `JainFirst.Pairwise.NativeParityDualCounts,
    `JainFirst.Pairwise.PlaneHandleHeightBand,
    `JainFirst.Pairwise.SpherePolarBandTopology,
    `JainFirst.Pairwise.PlaneHandlePolarCompletion,
    `JainFirst.Pairwise.PlaneHandlePolarCover,
    `JainFirst.Pairwise.PlaneHandleCompletedHomology]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 33 module was not imported: {moduleName}"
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
    logInfo m!"REVISION33_AXIOMS {entry.compress}"
  logInfo m!"Revision 33 axiom audit passed for {names.size} declarations."
