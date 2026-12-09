module

import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import Lean

/-!
# Exhaustive axiom audit for the actual three-end image implementation

Collect every constant whose defining module is the implementation module,
including public declarations, private helpers, equation lemmas and other
generated constants. Inspect each declaration's full transitive axiom set.
Only the three standard logical axioms of Lean's classical mathematics are
permitted. Missing source modules, missing public APIs and empty inventories
are errors. The emitted JSON preserves the actual module origin and privacy
of every inspected declaration.
-/

open Lean Elab Command

#check @JainFirst.Pairwise.nativeTraceEdgeEndMap_image_edgeStage_insert
#check @JainFirst.Pairwise.range_nativeTraceEndStageParam_outgoing
#check @JainFirst.Pairwise.exists_nativeTraceEnds_simultaneous_finite_chords
#check @JainFirst.Pairwise.exists_nativeTraceEnds_simultaneous_finite_chords_prescribedReferences
#check @JainFirst.Pairwise.exists_nativeTraceOutgoing_simultaneous_finite_chords
#check @JainFirst.Pairwise.nativeTraceOutgoingFinalFrameStripHomeomorph
#check @JainFirst.Pairwise.nativeTraceOutgoingFinalFrameIsolatedHomeomorph

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Actual cylindrical-end image implementation was not imported: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError "Actual cylindrical-end image audit found no implementation declarations"
  let required : Array Name := #[
    `JainFirst.Pairwise.contMDiff_nativeTraceSphereEndHomeomorph,
    `JainFirst.Pairwise.nativeTraceEdgeEndMap,
    `JainFirst.Pairwise.nativeTraceEdgeEndMap_at_edge,
    `JainFirst.Pairwise.nativeTraceEdgeEndMap_away,
    `JainFirst.Pairwise.contMDiff_nativeTraceEdgeEndMap,
    `JainFirst.Pairwise.nativeTraceOutgoingStage,
    `JainFirst.Pairwise.nativeTraceEdgeEndMap_image_edgeStage_insert,
    `JainFirst.Pairwise.nativeTraceEndStageParam,
    `JainFirst.Pairwise.contMDiff_nativeTraceEndStageParam,
    `JainFirst.Pairwise.range_nativeTraceEndStageParam_outgoing,
    `JainFirst.Pairwise.exists_nativeTraceEnds_simultaneous_finite_chords,
    `JainFirst.Pairwise.nativeTraceEnds_heightFlow_reference_eq,
    `JainFirst.Pairwise.exists_nativeTraceEnds_simultaneous_finite_chords_prescribedReferences,
    `JainFirst.Pairwise.exists_nativeTraceOutgoing_simultaneous_finite_chords,
    `JainFirst.Pairwise.nativeTraceOutgoingFinalFrameStripHomeomorph,
    `JainFirst.Pairwise.nativeTraceOutgoingFinalFrameIsolatedHomeomorph]
  for name in required do
    unless env.contains name do
      throwError m!"Missing actual cylindrical-end image API: {name}"
    unless names.contains name do
      throwError m!"Actual cylindrical-end image API has an unexpected module origin: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some idx := env.getModuleIdxFor? name |
      throwError m!"Implementation declaration has no module origin: {name}"
    let origin := env.header.moduleNames[idx.toNat]!
    unless origin == moduleName do
      throwError m!"Unexpected implementation origin for {name}: {origin}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson origin.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"NATIVE_CYLINDRICAL_ENDS_IMAGE_AXIOMS {entry.compress}"
  logInfo m!"Actual cylindrical-end image axiom audit passed for {names.size} declarations."
