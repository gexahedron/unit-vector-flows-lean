module

import JainFirst.Pairwise.Revision31
import all JainFirst.Pairwise.ContinuationNativeLabelledClass
import all JainFirst.Pairwise.ContinuationChartCaps
import all JainFirst.Pairwise.ContinuationNativeCappedClass
import all JainFirst.Pairwise.ContinuationFullWindowArea
import all JainFirst.Pairwise.ContinuationNativeClassArea
import all JainFirst.Pairwise.TrineContinuationClassArea
import all JainFirst.Pairwise.ContinuationNativeClassBoundary
import all JainFirst.Pairwise.PlaneHandleLocalTopology
import all JainFirst.Pairwise.PlaneHandleFourArms
import all JainFirst.Pairwise.SpherePolarCapTopology
import all JainFirst.Pairwise.OpenCoverHomologyComparison
import all JainFirst.Pairwise.TrineHeightInterpolation
import Lean

/-!
# Axiom audit for every declaration in the revision 31 modules

Private helpers, definitions, structure fields and generated declarations are
included. The command fails if a declaration uses any axiom other than the
three standard logical axioms of Lean's classical mathematics library.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.ContinuationNativeLabelledClass,
    `JainFirst.Pairwise.ContinuationChartCaps,
    `JainFirst.Pairwise.ContinuationNativeCappedClass,
    `JainFirst.Pairwise.ContinuationFullWindowArea,
    `JainFirst.Pairwise.ContinuationNativeClassArea,
    `JainFirst.Pairwise.TrineContinuationClassArea,
    `JainFirst.Pairwise.ContinuationNativeClassBoundary,
    `JainFirst.Pairwise.PlaneHandleLocalTopology,
    `JainFirst.Pairwise.PlaneHandleFourArms,
    `JainFirst.Pairwise.SpherePolarCapTopology,
    `JainFirst.Pairwise.OpenCoverHomologyComparison,
    `JainFirst.Pairwise.TrineHeightInterpolation]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 31 module was not imported: {moduleName}"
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
    logInfo m!"REVISION31_AXIOMS {entry.compress}"
  logInfo m!"Revision 31 axiom audit passed for {names.size} declarations."
