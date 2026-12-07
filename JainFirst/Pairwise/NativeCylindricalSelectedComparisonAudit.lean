module

public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonBoundary
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonBoundary
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonConstruction
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonConstruction
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
import all JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
import Lean

/-! Exhaustive actual-origin and exported-API audit for the selected cylindrical
comparison families. Every declaration originating in each of the five
implementation modules, including private and generated declarations, is
recursively checked against exactly `propext`, `Classical.choice`, and
`Quot.sound`. Required exported heads and their declaration kinds are fixed
below. Compiler/source/import/artifact fingerprints are recorded externally.
-/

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
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingProfile, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.cylindricalConfinementWindow, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.cylindricalOpenPerturbationRegion, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.finiteStripParameter_stripParameter, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_mem_Icc, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_chordFinish, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_stripParameter, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_nonpos, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_one_le, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contDiff_movingBoundaryClock_stripParameter, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contDiff_movingProfile_stripParameter, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingProfile_eq_shear, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.cylAmbientInclusion, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.cylAmbientOpen, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.cylAmbientNormalize, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.isOpen_cylAmbientOpen, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contMDiff_cylAmbientInclusion, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contMDiffOn_cylAmbientNormalize, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.mapsTo_cylAmbientInclusion, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.leftInverse_cylAmbientNormalize, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.isOpen_cylindricalOpenPerturbationRegion, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.tight_window_subset_interior_confinement, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compl_cylindricalOpen_subset_closure_compl_compact, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparisonBoundary, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exactOnStripData_ofStripData, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.boundary_window_bounds, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.ExteriorSplit, "definition"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family, "inductive")]),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparisonConstruction, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_family, "theorem")]),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retained_exteriorSplit, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retained_family, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retained_families, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retained_family_lower_structure, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retained_family_end_neighborhood_structure, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retained_family_end_fibre_structure, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retained_family_curvature_bound, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retained_family_curvature_bound_on_ball, "theorem")])]
  unless expected.size == 5 do
    throwError "Selected comparison audit must check five implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 41 do
    throwError "Selected comparison audit must check 41 required public heads"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 30 do
    throwError "Selected comparison audit must require 30 theorems"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 1 do
    throwError "Selected comparison audit expects one public inductive head"
  unless expected.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 10 do
    throwError "Selected comparison audit must require 10 definitions"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate selected cylindrical comparison implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Selected cylindrical comparison owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing selected cylindrical comparison implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Selected cylindrical comparison owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Selected cylindrical comparison owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Selected cylindrical comparison actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless #["theorem", "inductive", "definition"].contains expectedKind do
        throwError m!"Unsupported required selected cylindrical comparison declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate selected cylindrical comparison public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported selected cylindrical comparison public head: {name}"
      if isPrivateName name then
        throwError m!"Required selected cylindrical comparison head is private: {name}"
      unless names.contains name do
        throwError m!"Required selected cylindrical comparison head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required selected cylindrical comparison head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong selected cylindrical comparison declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive selected cylindrical comparison axiom in {name}: {axiomName}"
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
      logInfo m!"SELECTED_COMPARISON_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"SELECTED_COMPARISON_ORIGIN {summary.compress}"
