module

public import JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles
public import JainFirst.Pairwise.NativeSelectedStageLowDimConservationNoBubble
public import JainFirst.Pairwise.NativeSelectedStageLowDimConservationSelection
public import JainFirst.Pairwise.NativeSelectedStageLowDimConservation
import all JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles
import all JainFirst.Pairwise.NativeSelectedStageLowDimConservationNoBubble
import all JainFirst.Pairwise.NativeSelectedStageLowDimConservationSelection
import all JainFirst.Pairwise.NativeSelectedStageLowDimConservation
import Lean

/-! Exhaustive actual-origin, public-export, declaration-kind and recursive
standard-three-axiom audit of proper-stage low-dimensional energy and
integral-class conservation on the original supplied ordered selections.
The original profiles, complete ends and all chart jets remain unchanged
under the explicitly recorded final subsequence restriction. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.restrictedProfiles, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles, "definition"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.restrictedProfiles_input, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.restrictedProfiles_output, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.restrictedProfiles_strip, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.restrictedProfiles_concentration, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.nativeSelection_of_ordered, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.orderedSelection_restrict, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.ordinaryStage_selected_noBubble_conservation, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationNoBubble, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.SelectedBoundaryDisc, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationSelection, "structure"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.optionalDiscEnergy, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.SelectedDiscAlternative, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationSelection, "definition"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.ordinaryStage_lowDim_selected_energy, `JainFirst.Pairwise.NativeSelectedStageLowDimConservationSelection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.optionalDiscClass, `JainFirst.Pairwise.NativeSelectedStageLowDimConservation, "definition"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.selectedDiscAlternative_integral_class, `JainFirst.Pairwise.NativeSelectedStageLowDimConservation, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.ordinaryStage_lowDim_selected_conservation, `JainFirst.Pairwise.NativeSelectedStageLowDimConservation, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedStageLowDimConservation.ordinaryStage_lowDim_selected_class, `JainFirst.Pairwise.NativeSelectedStageLowDimConservation, "theorem")]
  unless required.size == 16 do
    throwError "Low-dimensional conservation required-head count mismatch"
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedStageLowDimConservationProfiles,
    `JainFirst.Pairwise.NativeSelectedStageLowDimConservationNoBubble,
    `JainFirst.Pairwise.NativeSelectedStageLowDimConservationSelection,
    `JainFirst.Pairwise.NativeSelectedStageLowDimConservation]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing low-dimensional conservation implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Low-dimensional conservation owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Low-dimensional conservation owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty low-dimensional conservation actual-origin inventory: {owner}"
    let ownerRequired := required.filter (fun row ↦ row.2.1 == owner)
    for (name, _, kind) in ownerRequired do
      if seen.contains name then
        throwError m!"Duplicate low-dimensional conservation required head: {name}"
      seen := seen.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported low-dimensional conservation public head: {name}"
      if isPrivateName name then
        throwError m!"Low-dimensional conservation required head is private: {name}"
      unless names.contains name do
        throwError m!"Low-dimensional conservation public head has the wrong actual owner: {name}"
      let actualKind := match fullEnv.find? name with
        | some (.thmInfo _) => "theorem"
        | some (.defnInfo _) => "definition"
        | some (.inductInfo _) => "structure"
        | _ => "other"
      unless actualKind == kind do
        throwError m!"Wrong declaration kind for {name}: expected {kind}, found {actualKind}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive low-dimensional conservation axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownerRequired.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_LOW_DIM_CONSERVATION_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson ownerRequired.size)]
    logInfo m!"NATIVE_LOW_DIM_CONSERVATION_ORIGIN {summary.compress}"
  unless seen.size == required.size do
    throwError "Low-dimensional conservation audit omitted required heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seen.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_LOW_DIM_CONSERVATION_SUMMARY {summary.compress}"
