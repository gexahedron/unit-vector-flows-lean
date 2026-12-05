module

public import JainFirst.Analysis.FiniteSeparatingObservations
import all JainFirst.Analysis.FiniteSeparatingObservations
public import JainFirst.Analysis.SmoothBoundedObservationIntegral
import all JainFirst.Analysis.SmoothBoundedObservationIntegral
public import JainFirst.Analysis.SmoothShiftObservationIntegral
import all JainFirst.Analysis.SmoothShiftObservationIntegral
public import JainFirst.Analysis.RegularZeroCoordinates
import all JainFirst.Analysis.RegularZeroCoordinates
public import JainFirst.Analysis.RegularZeroObservationCoordinates
import all JainFirst.Analysis.RegularZeroObservationCoordinates
public import JainFirst.Analysis.FiniteAveragedStripObservations
import all JainFirst.Analysis.FiniteAveragedStripObservations
public import JainFirst.Analysis.LocalActionFromPhysicalShift
import all JainFirst.Analysis.LocalActionFromPhysicalShift
public import JainFirst.Analysis.SmoothLocalActionFromObservations
import all JainFirst.Analysis.SmoothLocalActionFromObservations
public import JainFirst.Pairwise.NativeSelectedStageSmoothNativeZero
import all JainFirst.Pairwise.NativeSelectedStageSmoothNativeZero
public import JainFirst.Pairwise.NativeSelectedStageSmoothZeroCoordinates
import all JainFirst.Pairwise.NativeSelectedStageSmoothZeroCoordinates
public import JainFirst.Pairwise.NativeSelectedStageSmoothMoments
import all JainFirst.Pairwise.NativeSelectedStageSmoothMoments
public import JainFirst.Pairwise.NativeSelectedStageSmoothObservationData
import all JainFirst.Pairwise.NativeSelectedStageSmoothObservationData
public import JainFirst.Pairwise.NativeSelectedStageSmoothTranslation
import all JainFirst.Pairwise.NativeSelectedStageSmoothTranslation
import Lean

/-! Exhaustive actual-origin/exported-API audit for the full smooth local
translation construction on the unchanged retained selected section. All
private/generated declarations are included; recursive axioms are limited
to the standard three. Source/input provenance is pinned externally. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let expected : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Analysis.FiniteSeparatingObservations, #[
      (`JainFirst.Analysis.exists_finset_reconstruction_of_separating, "theorem")]),
    (`JainFirst.Analysis.SmoothBoundedObservationIntegral, #[
      (`JainFirst.Analysis.boundedObservationIntegral, "definition"),
      (`JainFirst.Analysis.boundedObservationIntegral_apply, "theorem"),
      (`JainFirst.Analysis.contDiff_integral_boundedObservation, "theorem"),
      (`JainFirst.Analysis.contDiff_compact_shiftObservation, "theorem")]),
    (`JainFirst.Analysis.SmoothShiftObservationIntegral, #[
      (`JainFirst.Analysis.contDiffOn_raw_shiftObservationIntegral, "theorem")]),
    (`JainFirst.Analysis.RegularZeroCoordinates, #[
      (`JainFirst.Analysis.RegularZeroCoordinates, "inductive"),
      (`JainFirst.Analysis.exists_regularZeroCoordinates, "theorem")]),
    (`JainFirst.Analysis.RegularZeroObservationCoordinates, #[
      (`JainFirst.Analysis.exists_regularZeroObservationCoordinates, "theorem")]),
    (`JainFirst.Analysis.FiniteAveragedStripObservations, #[
      (`JainFirst.Analysis.InteriorStripObservation, "inductive"),
      (`JainFirst.Analysis.InteriorStripObservation.functional, "definition"),
      (`JainFirst.Analysis.exists_finite_averagedStrip_reconstruction, "theorem")]),
    (`JainFirst.Analysis.LocalActionFromPhysicalShift, #[
      (`JainFirst.Analysis.exists_localShiftDomain, "theorem")]),
    (`JainFirst.Analysis.SmoothLocalActionFromObservations, #[
      (`JainFirst.Analysis.SmoothZeroObservationData, "inductive"),
      (`JainFirst.Analysis.SmoothRegionalZeroAction, "inductive"),
      (`JainFirst.Analysis.exists_smoothRegionalZeroAction, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageSmoothNativeZero, #[
      (`JainFirst.Pairwise.NativeSelectedStageSmooth.exists_nativeStrip_of_selectedZero, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageSmoothZeroCoordinates, #[
      (`JainFirst.Pairwise.NativeSelectedStageSmooth.exists_completed_regularZeroCoordinates, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageSmooth.exists_selected_regularZeroCoordinates, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageSmoothMoments, #[
      (`JainFirst.Pairwise.NativeSelectedStageSmooth.PhysicalMoment, "inductive"),
      (`JainFirst.Pairwise.NativeSelectedStageSmooth.exists_physicalMoment, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageSmoothObservationData, #[
      (`JainFirst.Pairwise.NativeSelectedStageSmooth.exists_selectedSmoothObservationData, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageSmoothTranslation, #[
      (`JainFirst.Pairwise.NativeSelectedStageSmooth.SelectedSmoothTranslationAt, "definition"),
      (`JainFirst.Pairwise.NativeSelectedStageSmooth.selectedSection_smoothLocalTranslation, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageSmooth.selectedMember_smoothLocalTranslation, "theorem")])]
  unless expected.size == 13 do
    throwError "Smooth selected translation audit must check thirteen implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 25 do
    throwError "Smooth selected translation audit must check twenty-five required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 17 do
    throwError "Smooth selected translation audit must require seventeen theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 5 do
    throwError "Smooth selected translation audit must require five structures"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 3 do
    throwError "Smooth selected translation audit must require three definitions"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate smooth selected translation implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Smooth selected translation owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing smooth selected translation implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Smooth selected translation owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Smooth selected translation owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Smooth selected translation actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required smooth selected translation declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate smooth selected translation public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported smooth selected translation public head: {name}"
      if isPrivateName name then
        throwError m!"Required smooth selected translation head is private: {name}"
      unless names.contains name do
        throwError m!"Required smooth selected translation head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required smooth selected translation head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong smooth selected translation declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive smooth selected translation axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let requiredKind := (required.find? (fun requirement ↦ requirement.1 == name)).map Prod.snd
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf (fullEnv.find? name).get!)),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson requiredKind.isSome),
        ("required_kind", toJson requiredKind),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"SMOOTH_SELECTED_TRANSLATION_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"SMOOTH_SELECTED_TRANSLATION_ORIGIN {summary.compress}"
