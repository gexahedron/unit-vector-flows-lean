module

public import JainFirst.Analysis.RegionalZeroActionCurve
import all JainFirst.Analysis.RegionalZeroActionCurve
public import JainFirst.Analysis.RepresentedZeroQuotientRestriction
import all JainFirst.Analysis.RepresentedZeroQuotientRestriction
public import JainFirst.Analysis.SmoothRegionalPhaseFixing
import all JainFirst.Analysis.SmoothRegionalPhaseFixing
public import JainFirst.Native.StripSlicedZeroCoordinates
import all JainFirst.Native.StripSlicedZeroCoordinates
public import JainFirst.Native.StripQuotientChartRetainedSlice
import all JainFirst.Native.StripQuotientChartRetainedSlice
public import JainFirst.Pairwise.NativeSelectedStageNearbyShiftOrbit
import all JainFirst.Pairwise.NativeSelectedStageNearbyShiftOrbit
public import JainFirst.Pairwise.NativeSelectedStageNativeQuotientCoverage
import all JainFirst.Pairwise.NativeSelectedStageNativeQuotientCoverage
import Lean

/-! Exhaustive actual-origin/exported-API audit for full original
selected-stage native quotient coverage. All seven implementation owners,
including every private/generated declaration, are recursively Std3-only.
Source/current-input/strict receipts are pinned externally. -/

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
    (`JainFirst.Analysis.RegionalZeroActionCurve, #[
      (`JainFirst.Analysis.SmoothRegionalZeroAction.exists_regionalShiftCurves, "theorem")]),
    (`JainFirst.Analysis.RepresentedZeroQuotientRestriction, #[
      (`JainFirst.Analysis.isOpenEmbedding_representedSlicedZeroLift, "theorem"),
      (`JainFirst.Analysis.isOpenEmbedding_representedZeroQuotient, "theorem")]),
    (`JainFirst.Analysis.SmoothRegionalPhaseFixing, #[
      (`JainFirst.Analysis.SmoothRegionalPhaseFixing, "inductive"),
      (`JainFirst.Analysis.SmoothRegionalZeroAction.exists_smoothRegionalPhaseFixing, "theorem")]),
    (`JainFirst.Native.StripSlicedZeroCoordinates, #[
      (`JainFirst.NativeInterface.V2.StripChart.exists_sliced_regularZeroCoordinates, "theorem")]),
    (`JainFirst.Native.StripQuotientChartRetainedSlice, #[
      (`JainFirst.NativeInterface.V2.StripSectionChart.exists_realized_stripChart_retaining_slice, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageNearbyShiftOrbit, #[
      (`JainFirst.Pairwise.NativeSelectedStageCoverage.exists_selectedStage_nearbyShiftOrbits, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageNativeQuotientCoverage, #[
      (`JainFirst.Pairwise.NativeSelectedStageCoverage.SelectedNativeQuotientChartAt, "definition"),
      (`JainFirst.Pairwise.NativeSelectedStageCoverage.selectedSection_nativeQuotientChart, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageCoverage.selectedMember_nativeQuotientCharts, "theorem"),
      (`JainFirst.Pairwise.NativeSelectedStageCoverage.selectedMember_nativeQuotientCoverage, "theorem")])]
  unless expected.size == 7 do
    throwError "Native selected quotient coverage audit must check seven implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 12 do
    throwError "Native selected quotient coverage audit must check twelve required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 10 do
    throwError "Native selected quotient coverage audit must require ten theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 1 do
    throwError "Native selected quotient coverage audit must require one structure"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 1 do
    throwError "Native selected quotient coverage audit must require one definition"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate native selected quotient coverage implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Native selected quotient coverage owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native selected quotient coverage implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native selected quotient coverage owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native selected quotient coverage owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Native selected quotient coverage actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required native selected quotient coverage declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate native selected quotient coverage public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native selected quotient coverage public head: {name}"
      if isPrivateName name then
        throwError m!"Required native selected quotient coverage head is private: {name}"
      unless names.contains name do
        throwError m!"Required native selected quotient coverage head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required native selected quotient coverage head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong native selected quotient coverage declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native selected quotient coverage axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_SELECTED_QUOTIENT_COVERAGE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_SELECTED_QUOTIENT_COVERAGE_ORIGIN {summary.compress}"
