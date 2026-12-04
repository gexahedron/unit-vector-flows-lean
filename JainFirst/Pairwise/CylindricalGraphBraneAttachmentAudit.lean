module

public import JainFirst.Pairwise.CylindricalGraphBraneAttachmentRemaining
public import JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower
public import JainFirst.Pairwise.CylindricalGraphBraneAttachmentUpper
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
import all JainFirst.Pairwise.CylindricalGraphBraneAttachmentRemaining
import all JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower
import all JainFirst.Pairwise.CylindricalGraphBraneAttachmentUpper
import all JainFirst.Pairwise.CylindricalGraphBraneAttachment
import Lean

/-! Exhaustive actual-origin, exported-public-head, and recursive standard-three-axiom audit
of the actual cylindrical graph brane constructions. Every private/generated
declaration of all four implementation origins is included. This audit makes
no compactness or regularity claim about the full noncompact branes. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.CylindricalGraphBraneAttachmentRemaining, #[
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.RemainingEdge,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingDartEquiv,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingActive,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.mem_remainingActive,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingCoordinateDiffeomorph,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingCoordinateDiffeomorph_apply,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingCoordinateDiffeomorph_derivative,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingCoordinateDiffeomorph_mpullback,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingCoordinateDiffeomorph_mem,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingParam,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingParam_smooth,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingParam_range,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingParam_isSmoothEmbedding,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingParam_isLagrangian,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingEmbedding,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingEmbedding_apply,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingStage_isCompact,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingEmbedding_range_isClosed,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.remainingEmbedding_range_nonempty]),
    (`JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower, #[
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.movedLowerParam,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.movedLowerParam_isSmoothEmbedding,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.movedLowerParam_isLagrangian,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.movedLowerParam_range,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.movedLowerEmbedding,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.movedLowerEmbedding_apply,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.movedLowerEmbedding_isProperMap,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.movedLowerEmbedding_range_isClosed,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_apply,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_range,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isLagrangian,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerEmbedding_isProperMap]),
    (`JainFirst.Pairwise.CylindricalGraphBraneAttachmentUpper, #[
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_apply,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_range,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isLagrangian,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperEmbedding_isProperMap]),
    (`JainFirst.Pairwise.CylindricalGraphBraneAttachment, #[
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerBrane,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerBrane_support,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerBrane_isManifold,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerBrane_isLagrangian,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.lowerBrane_isProperMap,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_support,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_isManifold,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_isLagrangian,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane_isProperMap,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.exists_nativeSections,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.sameHeight_lowerBrane_support,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.outgoingChords_finite,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.incomingChords_finite,
      `JainFirst.Pairwise.CylindricalGraphBraneAttachment.exists_selectedHeight_constructedBranes_finite])]
  unless owners.size == 4 do
    throwError "Cylindrical graph brane audit must have exactly four implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate cylindrical graph brane owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical graph brane implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical graph brane owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical graph brane owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty cylindrical graph brane actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate cylindrical graph brane required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical graph brane public head: {name}"
      if isPrivateName name then
        throwError m!"Cylindrical graph brane required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Cylindrical graph brane public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical graph brane axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_GRAPH_BRANE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CYLINDRICAL_GRAPH_BRANE_ORIGIN {summary.compress}"
  unless seenRequired.size == 52 do
    throwError "Cylindrical graph brane audit must check exactly 52 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_GRAPH_BRANE_SUMMARY {summary.compress}"
