module

public import JainFirst.Pairwise.GraphNativeDiscTransport
public import JainFirst.Pairwise.GraphNativeDiscTransportCounts
import all JainFirst.Pairwise.GraphNativeDiscTransport
import all JainFirst.Pairwise.GraphNativeDiscTransportCounts
import Lean

/-! Exhaustive actual-origin/exported-head/standard-three-axiom audit. Original physical image maps, full relative classes, marked quotients, finite fibres and coefficient weights are retained. The image index is the genuine original determinant transported through its actual inverse pair map; no independent target determinant calibration or new regular-family selection is inferred. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.GraphNativeDiscTransport, #[
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageSupport,
      `JainFirst.Pairwise.NativeGraphDiscTransport.image_mapsTo,
      `JainFirst.Pairwise.NativeGraphDiscTransport.inverse_mapsTo,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imagePoint,
      `JainFirst.Pairwise.NativeGraphDiscTransport.originalPoint,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageClassEquiv,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageMaslov,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageMaslov_class,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageStructure,
      `JainFirst.Pairwise.NativeGraphDiscTransport.sourceStructure_eq_pullback,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageModuliHomeomorph,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageModuliHomeomorph_eval,
      `JainFirst.Pairwise.NativeGraphDiscTransport.changeFibreStructure,
      `JainFirst.Pairwise.NativeGraphDiscTransport.changeFibreStructure_class,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageFibreEquiv,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageFibreEquiv_class,
      `JainFirst.Pairwise.NativeGraphDiscTransport.sourceFibre_finite,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageFibre_finite,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageFibre_card]),
    (`JainFirst.Pairwise.GraphNativeDiscTransportCounts, #[
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageBrane,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageBrane_evaluate_class,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imageFibre_weight,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imagePotential_eq_original,
      `JainFirst.Pairwise.NativeGraphDiscTransport.sourcePotential_eq_zero,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imagePotential_eq_zero,
      `JainFirst.Pairwise.NativeGraphDiscTransport.imagePotential_generic_eq_zero,
      `JainFirst.Pairwise.NativeGraphDiscTransport.timeOnePotential_eq_zero,
      `JainFirst.Pairwise.NativeGraphDiscTransport.timeOneFibre_card,
      `JainFirst.Pairwise.NativeGraphDiscTransport.timeOneOriginalBackgroundBrane,
      `JainFirst.Pairwise.NativeGraphDiscTransport.timeOneOriginalBackgroundBrane_evaluate,
      `JainFirst.Pairwise.NativeGraphDiscTransport.timeOneOriginalBackgroundPotential_eq_image,
      `JainFirst.Pairwise.NativeGraphDiscTransport.timeOneOriginalBackgroundPotential_eq_zero])]
  unless owners.size == 2 do
    throwError "GraphNativeDiscTransportAudit audit must have exactly 2 implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate GraphNativeDiscTransportAudit owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing GraphNativeDiscTransportAudit implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"GraphNativeDiscTransportAudit owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"GraphNativeDiscTransportAudit owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty GraphNativeDiscTransportAudit actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate GraphNativeDiscTransportAudit required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported GraphNativeDiscTransportAudit public head: {name}"
      if isPrivateName name then
        throwError m!"GraphNativeDiscTransportAudit required-public head is private: {name}"
      unless names.contains name do
        throwError m!"GraphNativeDiscTransportAudit public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive GraphNativeDiscTransportAudit axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_NATIVE_DISC_TRANSPORT_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_NATIVE_DISC_TRANSPORT_ORIGIN {summary.compress}"
  unless seenRequired.size == 32 do
    throwError "GraphNativeDiscTransportAudit audit must check exactly 32 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_NATIVE_DISC_TRANSPORT_SUMMARY {summary.compress}"
