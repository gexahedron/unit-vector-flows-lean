module

public import JainFirst.Pairwise.NativeAllStageRetainedConservation
import all JainFirst.Pairwise.NativeAllStageRetainedConservation
import Lean

/-!
# Retain the local relative-chain energy law

Audit the complete actual origin of the existing initial ordinary selector.
All seven source public heads have their owner, export status and declaration
kind checked. Every originating declaration is included, including private and
generated helpers, without a name-prefix filter. Recursive axioms must belong
to the standard three. The required initial-selector theorem retains its
original F/aL/rate/positive weight, packet, local system and base-product data.
The new action concerns only its universal local relative-chain law; it does
not upgrade an arbitrary packet that was selected earlier.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Pairwise.NativeAllStageRetainedConservation]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.requiredAllStageIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "definition"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.requiredAllStageIndex_base, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.requiredAllStageIndex_proper, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.retainedAllStageIndex_eq_requiredAllStageIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.allStage_lowDim_selected_conservation_of_requiredIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.allStage_lowDim_conservation_of_requiredIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem"),
    (`JainFirst.Pairwise.NativeAllStageRetainedConservation.selectedWeightOrder_with_originalPacket_retainedIndex, `JainFirst.Pairwise.NativeAllStageRetainedConservation, "theorem")]
  unless owners.size == 1 do
    throwError "Initial local relative-chain law audit requires one implementation owner"
  unless required.size == 7 do
    throwError "Initial local relative-chain law audit requires seven public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 6 do
    throwError "Initial local relative-chain law audit requires six public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 1 do
    throwError "Initial local relative-chain law audit requires one public definition"
  unless (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 do
    throwError "Initial local relative-chain law audit requires no public inductive heads"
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
      throwError m!"Duplicate initial local relative-chain law implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing initial local relative-chain law implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Initial local relative-chain law owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Initial local relative-chain law owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Initial local relative-chain law owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Pairwise.NativeAllStageRetainedConservation" then
      unless owners.contains imp.module do
        throwError m!"Imported initial local relative-chain law source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate initial local relative-chain law required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required initial local relative-chain law head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported initial local relative-chain law public head: {name}"
    if isPrivateName name then
      throwError m!"Required initial local relative-chain law public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required initial local relative-chain law head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required initial local relative-chain law head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required initial local relative-chain law head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required initial local relative-chain law head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required initial local relative-chain law head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"INITIAL_RELATIVE_CHAIN_LAW_PUBLIC {row.compress}"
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
      throwError m!"Initial local relative-chain law actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Initial local relative-chain law actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive initial local relative-chain law axiom in {name}: {axiomName}"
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
      logInfo m!"INITIAL_RELATIVE_CHAIN_LAW_AXIOMS {row.compress}"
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
    logInfo m!"INITIAL_RELATIVE_CHAIN_LAW_ORIGIN {summary.compress}"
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
  logInfo m!"INITIAL_RELATIVE_CHAIN_LAW_TOTAL {summary.compress}"
