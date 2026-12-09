module

public import JainFirst.Unconditional.NativeTrineRetainedCritical.Main
public import JainFirst.Unconditional.NativeTrineRetainedCritical.Check
import all JainFirst.Unconditional.NativeTrineRetainedCritical.Main
import all JainFirst.Unconditional.NativeTrineRetainedCritical.Check
import Lean

/-!
# Exhaustive actual-origin audit of the retained critical shape

Both implementation origins, including every private/generated declaration,
are enumerated by actual module ownership. Public heads must have the stated
owner and kind, and every recursively collected axiom must belong to Std3.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.NativeTrineRetainedCritical.Main,
    `JainFirst.Unconditional.NativeTrineRetainedCritical.Check]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.NativeTrineRetainedCritical.exists_same_profile_criticalBoundaryProfile,
      `JainFirst.Unconditional.NativeTrineRetainedCritical.Main, "theorem"),
    (`JainFirst.Unconditional.NativeTrineRetainedCritical.selected_concentration_shape,
      `JainFirst.Unconditional.NativeTrineRetainedCritical.Main, "theorem"),
    (`JainFirst.Unconditional.NativeTrineRetainedCritical.selected_concentration_source_energy,
      `JainFirst.Unconditional.NativeTrineRetainedCritical.Main, "theorem"),
    (`JainFirst.Unconditional.NativeTrineRetainedCritical.Check.original_action_expanded,
      `JainFirst.Unconditional.NativeTrineRetainedCritical.Check, "theorem"),
    (`JainFirst.Unconditional.NativeTrineRetainedCritical.Check.retained_selected_profile_alternative,
      `JainFirst.Unconditional.NativeTrineRetainedCritical.Check, "theorem")]
  unless owners.size == 2 do
    throwError "Retained local-S critical shape audit requires two implementation owners"
  unless required.size == 5 do
    throwError "Retained local-S critical shape audit requires five public heads"
  unless required.all (fun row ↦ row.2.2 == "theorem") do
    throwError "Retained local-S critical shape required public heads must be theorems"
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
      throwError m!"Duplicate retained local-S critical shape implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing retained local-S critical shape implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Retained local-S critical shape owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Retained local-S critical shape owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Retained local-S critical shape owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeTrineRetainedCritical." then
      unless owners.contains imp.module do
        throwError m!"Imported retained local-S critical shape source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate retained local-S critical shape required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required retained local-S critical shape head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported retained local-S critical shape public head: {name}"
    if isPrivateName name then
      throwError m!"Required retained local-S critical shape public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required retained local-S critical shape head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required retained local-S critical shape head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required retained local-S critical shape head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required retained local-S critical shape head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required retained local-S critical shape head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"TRINE_RETAINED_CRITICAL_PUBLIC {row.compress}"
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
      throwError m!"Retained local-S critical shape actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Retained local-S critical shape actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive retained local-S critical shape axiom in {name}: {axiomName}"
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
      logInfo m!"TRINE_RETAINED_CRITICAL_AXIOMS {row.compress}"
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
    logInfo m!"TRINE_RETAINED_CRITICAL_ORIGIN {summary.compress}"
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
  logInfo m!"TRINE_RETAINED_CRITICAL_TOTAL {summary.compress}"
