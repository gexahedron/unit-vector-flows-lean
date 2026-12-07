module

public import JainFirst.Pairwise.NativeContinuationBoundaryCollarCore
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarCore
public import JainFirst.Pairwise.NativeContinuationBoundaryCollar
import all JainFirst.Pairwise.NativeContinuationBoundaryCollar
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarSewing
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarSewing
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarArea
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarArea
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarBounds
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarBounds
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarSelected
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarSelected
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarRelative
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarRelative
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarActualArea
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarActualArea
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarSelectedArea
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarSelectedArea
import Lean

/-!
# Exhaustive audit of the actual continuation boundary collar

Every declaration originating in the nine implementation modules, including
private and generated declarations, is audited recursively against the standard
three axioms. The eighty-four required public heads retain their actual module
owners, export visibility and kernel declaration kinds: sixty-nine theorems and
fifteen definitions. Imported substitutes cannot satisfy this contract.

This scope includes the full-product band, native attachment, continuous sewing,
actual product-form area, both-oriented uniform bounds, both actual comparison
directions and the literal translated relative family. Compiler and source
acceptance, including the separately owned relative-family dependency, are
recorded independently. This audit source alone grants no proof status.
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
    (`JainFirst.Pairwise.NativeContinuationBoundaryCollarCore, #[
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar_compactFactor, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar_planar_re, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar_zero, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar_mem_lower, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar_zero_mem, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar_one, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar_comp, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar_planar_real, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_collar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.contMDiff_collar, "theorem")]),
    (`JainFirst.Pairwise.NativeContinuationBoundaryCollar, #[
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.nativeCollar, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.physicalCollar, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.physicalCollar_eq_native, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.nativeCollar_compactFactor, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.nativeCollar_one, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.nativeCollar_zero_mem, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.nativeCollar_atOutput, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.nativeCollar_atInput, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_nativeCollar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.contMDiff_nativeLowerBoundary, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.contMDiff_physicalCollar, "theorem")]),
    (`JainFirst.Pairwise.NativeContinuationBoundaryCollarSewing, #[
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.originalReadout, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.adjoinedMap, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.adjoinedMap_eq_collar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.adjoinedMap_eq_original, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.adjoinedMap_original, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_adjoinedMap, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.upperHalf, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.lowerHalf, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collaredSquare, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collaredSquare_original, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collaredSquare_collar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.exists_nativeCollaredSquare, "theorem")]),
    (`JainFirst.Pairwise.NativeContinuationBoundaryCollarArea, #[
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.fullAreaDensity, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.fullArea, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.complex_areaDensity, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.collar_compact_derivative_zero, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.fullAreaDensity_eq_planar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.fullArea_eq_planar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.fullArea_eq_endpoint_correction, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.physicalCollar_areaDensity, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.exists_uniform_fullArea_bound, "theorem")]),
    (`JainFirst.Pairwise.NativeContinuationBoundaryCollarBounds, #[
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.orientedRoundTrip, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.contDiff_orientedRoundTrip, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.orientedRoundTrip_mem_Icc, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.abs_deriv_orientedRoundTrip, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.integral_abs_deriv_orientedRoundTrip_le_two, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.exists_uniform_orientedRoundTrip_fullArea_bound, "theorem")]),
    (`JainFirst.Pairwise.NativeContinuationBoundaryCollarSelected, #[
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar_one, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar_zero_mem, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar_zero_mem_branes, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar_compactFactor, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar_planar_re, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar_mem_lower, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar_chordStart, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar_chordFinish, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_selectedCollar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollar_eq_native, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.contMDiff_selectedCollar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.exists_selectedCollaredSquare, "theorem")]),
    (`JainFirst.Pairwise.NativeContinuationBoundaryCollarRelative, #[
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_relativeCompactClock, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_one, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_zero_mem, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_zero_mem_branes, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_compactFactor, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_planar_re, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_mem_lower, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_physical, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_chordStart, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_chordFinish, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.continuous_relativeCollar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollar_eq_native, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.contMDiff_relativeCollar, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.exists_relativeCollaredSquare, "theorem")]),
    (`JainFirst.Pairwise.NativeContinuationBoundaryCollarActualArea, #[
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollarArea, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.relativeCollarArea_eq_fullArea, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.exists_uniform_actualRelativeCollar_area_bound, "theorem")]),
    (`JainFirst.Pairwise.NativeContinuationBoundaryCollarSelectedArea, #[
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.integral_abs_deriv_movingBoundaryClock_le_one, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollarArea, "definition"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.selectedCollarArea_eq_fullArea, "theorem"),
      (`JainFirst.Pairwise.NativeContinuationBoundaryCollar.exists_uniform_selectedCollar_area_bound, "theorem")])]
  unless owners.size == 9 do
    throwError "Unexpected continuation boundary collar origin count"
  unless owners.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 84 do
    throwError "Continuation boundary collar audit must check eighty-four required public heads"
  unless owners.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "theorem")).size) 0 == 69 do
    throwError "Continuation boundary collar audit must require sixty-nine public theorems"
  unless owners.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "definition")).size) 0 == 15 do
    throwError "Continuation boundary collar audit must require fifteen public definitions"
  unless owners.foldl (fun (count : Nat) entry ↦ count +
      (entry.2.filter (fun requirement ↦ requirement.2 == "inductive")).size) 0 == 0 do
    throwError "Continuation boundary collar audit has no required structure inductives"
  let requiredStructures : Array Name := #[]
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
      logInfo m!"NATIVE_CONTINUATION_BOUNDARY_COLLAR_ORIGIN_DECL {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_CONTINUATION_BOUNDARY_COLLAR_ORIGIN_SUMMARY {summary.compress}"
  unless seenRequired.size == 84 do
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
  logInfo m!"NATIVE_CONTINUATION_BOUNDARY_COLLAR_ORIGIN_TOTAL {summary.compress}"
