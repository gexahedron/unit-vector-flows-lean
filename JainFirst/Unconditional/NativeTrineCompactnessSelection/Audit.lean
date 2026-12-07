module

public import JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps
public import JainFirst.Unconditional.NativeTrineCompactnessSelection.Selection
public import JainFirst.Unconditional.NativeTrineCompactnessSelection.Consumers
import all JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps
import all JainFirst.Unconditional.NativeTrineCompactnessSelection.Selection
import all JainFirst.Unconditional.NativeTrineCompactnessSelection.Consumers
import Lean

/-!
# Exhaustive actual-origin audit of the single local-S compactness selection

Every implementation-origin declaration is audited, including private helpers,
structure projections, recursors and generated names. Required public heads
must be exported from their literal recorded modules with the expected kind.
Recursive axioms are restricted to `propext`, `Classical.choice`, `Quot.sound`.
The output binds each required elaborated type and every declaration's axiom
closure. It is an audit of this contribution, not acceptance of downstream
native compactification, collars or the separate index-two breaking action.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps,
    `JainFirst.Unconditional.NativeTrineCompactnessSelection.Selection,
    `JainFirst.Unconditional.NativeTrineCompactnessSelection.Consumers]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.selectedChainCap,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "definition"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.selectedChainCap_pos,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.concentrationCap,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "definition"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.concentrationCap_pos,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.relativeChainCap,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "definition"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.relativeChainCap_pos,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.compactnessCap,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "definition"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.compactnessCap_pos,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.compactnessCap_le_selectedChainCap,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.compactnessCap_le_concentrationCap,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.compactnessCap_le_relativeChainCap,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Caps, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.RetainedSelection,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Selection, "inductive"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.RetainedSelection.base_relative,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Selection, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.exists_retainedSelection,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Selection, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.RetainedSelection.selected_chain,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Consumers, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.RetainedSelection.concentration_alternative,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Consumers, "theorem"),
    (`JainFirst.Unconditional.NativeTrineCompactnessSelection.RetainedSelection.relative_chain,
      `JainFirst.Unconditional.NativeTrineCompactnessSelection.Consumers, "theorem")]
  unless owners.size == 3 do
    throwError "Local-S compactness-selection audit requires exactly three implementation owners"
  unless required.size == 17 do
    throwError "Local-S compactness-selection audit requires exactly seventeen public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 12 do
    throwError "Local-S compactness-selection audit requires exactly twelve public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 4 do
    throwError "Local-S compactness-selection audit requires exactly four public definitions"
  unless (required.filter (fun row ↦ row.2.2 == "inductive")).size == 1 do
    throwError "Local-S compactness-selection audit requires exactly one public inductive head"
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
      throwError m!"Duplicate local-S compactness-selection implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing local-S compactness-selection implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Local-S compactness-selection owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Local-S compactness-selection owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Local-S compactness-selection owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeTrineCompactnessSelection." then
      unless owners.contains imp.module do
        throwError m!"Imported local-S compactness-selection source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate local-S compactness-selection required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required local-S compactness-selection head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported local-S compactness-selection public head: {name}"
    if isPrivateName name then
      throwError m!"Required local-S compactness-selection public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required local-S compactness-selection head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required local-S compactness-selection head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required local-S compactness-selection head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required local-S compactness-selection head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required local-S compactness-selection head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"TRINE_COMPACTNESS_SELECTION_PUBLIC {row.compress}"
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
      throwError m!"Local-S compactness-selection actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Local-S compactness-selection actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive local-S compactness-selection axiom in {name}: {axiomName}"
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
      logInfo m!"TRINE_COMPACTNESS_SELECTION_AXIOMS {row.compress}"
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
    logInfo m!"TRINE_COMPACTNESS_SELECTION_ORIGIN {summary.compress}"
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
  logInfo m!"TRINE_COMPACTNESS_SELECTION_TOTAL {summary.compress}"
