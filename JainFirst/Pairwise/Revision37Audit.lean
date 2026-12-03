module

import JainFirst.Pairwise.Revision37
import all JainFirst.Floer.SignedSquareReflection
import all JainFirst.Native.StripReversalIsolated
import all JainFirst.Native.StripReversalClass
import all JainFirst.Pairwise.TrineHeightIsolatedSymmetries
import all JainFirst.Pairwise.TrineHeightTailC1
import all JainFirst.Pairwise.TrineHeightDecay
import all JainFirst.Pairwise.TrineHeightDecayAcceptance
import all JainFirst.Pairwise.TrineHeightFrozen
import all JainFirst.Native.CompactDiscPolynomialSolutions
import all JainFirst.Native.CompactDiscPolynomialDensity
import all JainFirst.Native.CompactDiscPolynomialWeak
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.Native.CompactDiscTrineRange
import all JainFirst.Native.CompactDiscTrineSlice
import all JainFirst.Native.CompactDiscPolynomialCompletion
import all JainFirst.Native.CompactDiscTrineRegularity
import all JainFirst.Pairwise.NativeCylindricalTraceCharacters
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import Lean

/-!
# Axiom audit for every declaration in the revision 37 implementation

All implementation modules are included, together with private helpers,
definitions, structure fields and generated declarations. The command fails
if any declaration uses an axiom other than the three standard logical axioms
of Lean's classical mathematics library.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.SignedSquareReflection,
    `JainFirst.Native.StripReversalIsolated,
    `JainFirst.Native.StripReversalClass,
    `JainFirst.Pairwise.TrineHeightIsolatedSymmetries,
    `JainFirst.Pairwise.TrineHeightTailC1,
    `JainFirst.Pairwise.TrineHeightDecay,
    `JainFirst.Pairwise.TrineHeightDecayAcceptance,
    `JainFirst.Pairwise.TrineHeightFrozen,
    `JainFirst.Native.CompactDiscPolynomialSolutions,
    `JainFirst.Native.CompactDiscPolynomialDensity,
    `JainFirst.Native.CompactDiscPolynomialWeak,
    `JainFirst.Native.CompactDiscTrineKernel,
    `JainFirst.Native.CompactDiscTrineRange,
    `JainFirst.Native.CompactDiscTrineSlice,
    `JainFirst.Native.CompactDiscPolynomialCompletion,
    `JainFirst.Native.CompactDiscTrineRegularity,
    `JainFirst.Pairwise.NativeCylindricalTraceCharacters,
    `JainFirst.Native.TrineDiscEvaluationHomeomorph]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 37 module was not imported: {moduleName}"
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
    logInfo m!"REVISION37_AXIOMS {entry.compress}"
  logInfo m!"Revision 37 axiom audit passed for {names.size} declarations."
