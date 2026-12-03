module

import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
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

#check @JainFirst.Pairwise.GraphTrace.edgeHamiltonianFlow_mpullback
#check @JainFirst.Pairwise.GraphTrace.edgeHamiltonianTimeDiffeomorph_mpullback
#check @JainFirst.Pairwise.GraphTrace.nativeSphereEndDiffeomorph
#check @JainFirst.Pairwise.GraphTrace.nativeSphereEndDiffeomorph_eq_actual
#check @JainFirst.Pairwise.GraphTrace.nativeSphereEndDiffeomorph_mpullback
#check @JainFirst.Pairwise.nativeEndPairRead
#check @JainFirst.Pairwise.contMDiff_nativeEndPairRead
#check @JainFirst.Pairwise.mfderiv_nativeEndPairRead
#check @JainFirst.Pairwise.nativeEndPairRead_mpullback
#check @JainFirst.Pairwise.sphereProductForm_eq_nativeEndPairs
#check @JainFirst.Pairwise.nativeActualSphereEnd_mpullback
#check @JainFirst.Pairwise.nativeTraceEdgeEndMap_mpullback
#check @JainFirst.Pairwise.nativeTraceEdgeEndMap_injective
#check @JainFirst.Pairwise.nativeTraceEdgeEndMap_injective_mfderiv
#check @JainFirst.Pairwise.nativeTraceEndStageParam_isLagrangianEmbedding
#check @JainFirst.Pairwise.nativeTraceEndStageBrane
#check @JainFirst.Pairwise.nativeTraceEndStageBrane_support
#check @JainFirst.Pairwise.nativeTraceEndStageBrane_valid
#check @JainFirst.Pairwise.nativeTraceEndStageBrane_outgoing_support

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.NativeCylindricalEndsLagrangian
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
    `JainFirst.Pairwise.GraphTrace.edgeHamiltonianFlow_mpullback,
    `JainFirst.Pairwise.GraphTrace.edgeHamiltonianTimeDiffeomorph_mpullback,
    `JainFirst.Pairwise.GraphTrace.nativeSphereEndDiffeomorph,
    `JainFirst.Pairwise.GraphTrace.nativeSphereEndDiffeomorph_eq_actual,
    `JainFirst.Pairwise.GraphTrace.nativeSphereEndDiffeomorph_mpullback,
    `JainFirst.Pairwise.nativeEndPairRead,
    `JainFirst.Pairwise.contMDiff_nativeEndPairRead,
    `JainFirst.Pairwise.mfderiv_nativeEndPairRead,
    `JainFirst.Pairwise.nativeEndPairRead_mpullback,
    `JainFirst.Pairwise.sphereProductForm_eq_nativeEndPairs,
    `JainFirst.Pairwise.nativeActualSphereEnd_mpullback,
    `JainFirst.Pairwise.nativeTraceEdgeEndMap_mpullback,
    `JainFirst.Pairwise.nativeTraceEdgeEndMap_injective,
    `JainFirst.Pairwise.nativeTraceEdgeEndMap_injective_mfderiv,
    `JainFirst.Pairwise.nativeTraceEndStageParam_isLagrangianEmbedding,
    `JainFirst.Pairwise.nativeTraceEndStageBrane,
    `JainFirst.Pairwise.nativeTraceEndStageBrane_support,
    `JainFirst.Pairwise.nativeTraceEndStageBrane_valid,
    `JainFirst.Pairwise.nativeTraceEndStageBrane_outgoing_support]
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
