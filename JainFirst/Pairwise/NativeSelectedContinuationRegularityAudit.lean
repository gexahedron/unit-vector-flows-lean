module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityLocal
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityGlobal
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompact
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityMoving
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityBranes
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityOrdinary
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactCases
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityMovingSelected
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactEnds
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityIncoming
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityLocal
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityGlobal
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityData
import all JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityCompact
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityMoving
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityBranes
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityOrdinary
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactCases
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityMovingSelected
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactEnds
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityIncoming
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected
import all JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper
import Lean

/-!
# Exhaustive origin and recursive axiom audit for native continuation regularity

The inventory is selected by the actual compiled module index, including every
private and generated declaration. Required public heads must have the exact
origin, exported visibility and `ConstantInfo` kind listed below. The chart
structure is an inductive declaration and is additionally checked against Lean's
structure metadata. Every originating declaration emits its actual kind.

Only `propext`, `Classical.choice`, and `Quot.sound` are allowed recursively.
The explicit required public inventory is frozen below; the full generated
inventory is read from the compiled environment during this audit.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let constantKind : ConstantInfo → String := fun
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let owners : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityLocal, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_localRegularParameters, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_nativeLocalRegularParameters, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityGlobal, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.NativeCarrier, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.nativeCarrier_secondCountable, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_dense_nativeRegularParameters, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_nativeRegularParameters, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_commonRegularParameter_mem_open, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_commonRegularParameter_mem_ball, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityData, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.RetainedNativeChart, "inductive"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.NativeRegularAt, "definition")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.RetainedNativeChart.exists_localRegularParameters, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_dense_nativeRegularAt_of_retainedCharts, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_nativeRegularAt_of_retainedCharts, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityCompact, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_actualCompactContinuation_regularChart, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityMoving, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_actualMovingContinuation_retainedRegularChart, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityBranes, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_braneCompactContinuation_regularChart, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_braneCompactContinuation_regular, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityOrdinary, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedOrdinaryFixedPair_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedOrdinaryFamily_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_retainedOrdinaryAllStages_regular_mem_ball, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_retainedOrdinaryFamilies_regular_mem_ball, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactCases, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_compactTraceEndPhysical_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_compactTraceEndFinal_regular, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityMovingSelected, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.regularityMovingLowerBrane, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.regularityMovingUpperBrane, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_retainedRegularChart_of_actualSpectra, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_retainedRegularChart_of_originalPacketWeight, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_residualRegular_of_originalPacketWeight, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_input_chords_finite, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_output_chords_finite, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedMoving_residualAllChords_of_originalPacketWeight, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedMovingFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_SelectedMovingFamilyRegular, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactEnds, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactPhysicalFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactFinalFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedCompactCylindricalPhysical_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedCompactCylindricalFinal_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.retainedCompactPhysical_chords_finite, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedCompactPhysicalFamily_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedCompactFinalFamily_regular, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityIncoming, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryToIncomingFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.IncomingToOrdinaryFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedOrdinaryToIncomingPhysical_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedIncomingToOrdinaryPhysical_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedOrdinaryToIncomingFamily_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_retainedIncomingToOrdinaryFamily_regular, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedCompact_endJetsAt, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.selectedCompact_chords_finite, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedCompactFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_SelectedCompactFamilyRegular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.OrdinaryToSelectedIncomingFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.SelectedIncomingToOrdinaryFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_OrdinaryToSelectedIncomingFamilyRegular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_SelectedIncomingToOrdinaryFamilyRegular, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularityPaper, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation, "inductive"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperFamilyRegular, "definition"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_paperContinuation_regular, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_oneParameter_for_paperContinuations_mem_open, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_oneParameter_for_paperContinuations_mem_ball, "theorem")])]
  unless owners.size == 14 do
    throwError "Unexpected continuation regularity origin count"
  let requiredStructures : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedContinuationRegularity.RetainedNativeChart]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut seenStructures : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate implementation origin: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Unfrozen or empty required public-head inventory: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Origin is not a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Origin is not a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual-origin inventory: {owner}"
    for (name, expectedKind) in required do
      if seenRequired.contains name then
        throwError m!"Duplicate required public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported required public head: {name}"
      if isPrivateName name then
        throwError m!"Required public head is private: {name}"
      unless names.contains name do
        throwError m!"Required public head has the wrong actual origin: {name}"
      let some info := fullEnv.find? name |
        throwError m!"Missing required declaration information: {name}"
      let actualKind := constantKind info
      unless actualKind == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, found {actualKind}"
      if requiredStructures.contains name then
        unless expectedKind == "inductive" && isStructure fullEnv name do
          throwError m!"Required chart structure is not an actual structure inductive: {name}"
        seenStructures := seenStructures.push name
    for name in names do
      let some info := fullEnv.find? name |
        throwError m!"Missing actual-origin declaration information: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (constantKind info)),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONTINUATION_REGULARITY_ORIGIN_DECL {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CONTINUATION_REGULARITY_ORIGIN_SUMMARY {summary.compress}"
  unless seenRequired.size == 60 do
    throwError "Unexpected required public-head count"
  unless seenStructures.size == requiredStructures.size &&
      requiredStructures.all (fun name ↦ seenStructures.contains name) do
    throwError "Missing required actual structure check"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_REGULARITY_ORIGIN_TOTAL {summary.compress}"
