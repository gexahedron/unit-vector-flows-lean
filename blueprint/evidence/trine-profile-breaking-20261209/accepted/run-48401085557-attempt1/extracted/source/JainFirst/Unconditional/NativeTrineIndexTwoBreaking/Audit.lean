module

public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Input
public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check
public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Isolation
public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles
public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking
import all JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Input
import all JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check
import all JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Isolation
import all JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles
import all JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking
import Lean

/-!

Recovered and extended from `46f2574f762ab1a9e8383428955e9bc66b640f3f`: the fixed-input
interface and independently expanded consumer are now exhaustive audited owners.
# Exhaustive actual-origin audit of retained local-S index-two breaking

All implementation-origin declarations are audited, including private helpers,
local instances, structure projections, recursors and generated names. Required
public heads must be exported from their actual modules with the expected kind.
Recursive axioms are restricted to `propext`, `Classical.choice`, `Quot.sound`.
The output binds each required elaborated type and every declaration's axiom
closure. Original profiles, full chords, centres, subsequence and weight are
part of the mathematical acceptance contract checked separately in `Check`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Input,
    `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check,
    `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Isolation,
    `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles,
    `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.RetainedInput,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Input, "inductive"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check.original_action_expanded,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check.original_selector_retains_fixed_input,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Check, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.isolated_of_actualIndex_one,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Isolation, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.local_index_eq_of_certified,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.source_energy_and_nonstationarity,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.selected_family_nonempty,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.ProfileAccounting,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, "inductive"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.selected_profile_accounting,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.ProfileAccounting.index_two_of_one,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.ProfileAccounting.index_one_of_two,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.SelectedBreaking,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking, "inductive"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.SelectedBreaking.toBrokenStrip,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking, "definition"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.SelectedBreaking.converges,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.SelectedBreaking.energy_eq,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.SelectedBreaking.full_index_two_of_one,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.SelectedBreaking.full_index_one_of_two,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.exists_selectedBreaking,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking, "theorem"),
    (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.exists_same_profile_brokenStrip,
      `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking, "theorem")]
  unless owners.size == 5 do
    throwError "Retained local-S index-two breaking audit requires five implementation owners"
  unless required.size == 19 do
    throwError "Retained local-S index-two breaking audit requires nineteen public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 15 do
    throwError "Retained local-S index-two breaking audit requires fifteen public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 1 do
    throwError "Retained local-S index-two breaking audit requires one public definition"
  unless (required.filter (fun row ↦ row.2.2 == "inductive")).size == 3 do
    throwError "Retained local-S index-two breaking audit requires three public inductive heads"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate retained local-S index-two breaking implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing retained local-S index-two breaking implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Retained local-S index-two breaking owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Retained local-S index-two breaking owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Retained local-S index-two breaking owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeTrineIndexTwoBreaking." then
      unless owners.contains imp.module do
        throwError m!"Imported retained local-S index-two breaking source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate retained local-S index-two breaking required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required retained local-S index-two breaking head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported retained local-S index-two breaking public head: {name}"
    if isPrivateName name then
      throwError m!"Required retained local-S index-two breaking public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required retained local-S index-two breaking head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required retained local-S index-two breaking head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required retained local-S index-two breaking head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required retained local-S index-two breaking head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required retained local-S index-two breaking head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"TRINE_INDEX_TWO_BREAKING_PUBLIC {row.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Retained local-S index-two breaking actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Retained local-S index-two breaking actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive retained local-S index-two breaking axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"TRINE_INDEX_TWO_BREAKING_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"TRINE_INDEX_TWO_BREAKING_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"TRINE_INDEX_TWO_BREAKING_TOTAL {summary.compress}"
