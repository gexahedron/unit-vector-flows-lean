module

import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Lean

/-!
# Exhaustive module-origin axiom audit

Inspect every environment constant originating in the implementation module,
including public heads, private helpers, equation lemmas and other generated
constants. Recursive collectAxioms must return only the three standard logical
axioms. Require the module, a nonempty complete inventory, and every public
head at its exact expected origin. JSON output records each inspected name,
actual origin, privacy and transitive axiom list.
-/

open Lean Elab Command

#check @JainFirst.Pairwise.nativeTraceEndFamilyChord
#check @JainFirst.Pairwise.nativeTraceEnds_nondegenerate_of_endpoints
#check @JainFirst.Pairwise.nativeTraceEnds_uniform_spectralWeight_of_endpoints
#check @JainFirst.Pairwise.exists_nativeTraceEnds_uniform_spectralWeight
#check @JainFirst.Pairwise.exists_nativeTraceEnds_uniform_spectralWeight_prescribedReferences

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.NativeCylindricalEndsSpectral
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Outgoing-end implementation module was not imported: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError "Outgoing-end audit found no implementation declarations"
  let required : Array Name := #[
    `JainFirst.Pairwise.nativeTraceEndFamilyChord,
    `JainFirst.Pairwise.nativeTraceEnds_nondegenerate_of_endpoints,
    `JainFirst.Pairwise.nativeTraceEnds_uniform_spectralWeight_of_endpoints,
    `JainFirst.Pairwise.exists_nativeTraceEnds_uniform_spectralWeight,
    `JainFirst.Pairwise.exists_nativeTraceEnds_uniform_spectralWeight_prescribedReferences]
  for name in required do
    unless env.contains name do
      throwError m!"Missing outgoing-end public API: {name}"
    unless names.contains name do
      throwError m!"Outgoing-end API has an unexpected module origin: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some idx := env.getModuleIdxFor? name |
      throwError m!"Outgoing-end declaration has no module origin: {name}"
    let origin := env.header.moduleNames[idx.toNat]!
    unless origin == moduleName do
      throwError m!"Unexpected outgoing-end implementation origin for {name}: {origin}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson origin.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"OUTGOING_END_AXIOMS {entry.compress}"
  logInfo m!"Outgoing-end axiom audit passed for {names.size} declarations."
