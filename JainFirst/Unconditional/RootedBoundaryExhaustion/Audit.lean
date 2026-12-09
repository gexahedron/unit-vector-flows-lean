module

public import JainFirst.Unconditional.RootedBoundaryExhaustion.SourceIndex
public import JainFirst.Unconditional.RootedBoundaryExhaustion.Main
public import JainFirst.Unconditional.RootedBoundaryExhaustion.Check
import all JainFirst.Unconditional.RootedBoundaryExhaustion.SourceIndex
import all JainFirst.Unconditional.RootedBoundaryExhaustion.Main
import all JainFirst.Unconditional.RootedBoundaryExhaustion.Check
import Lean

/-!
# Exhaustive actual-origin audit of rooted given-boundary exhaustion

Inventory all three implementation origins, including every private helper,
local instance and generated declaration. Check the actual owner, export,
kind and closed elaborated type of all six required public heads. Emit
every owned declaration with its recursive axiom closure and reject
anything beyond `propext`, `Classical.choice`, `Quot.sound`. Compiler
receipts and source review remain separate from qualified acceptance.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.RootedBoundaryExhaustion.SourceIndex,
    `JainFirst.Unconditional.RootedBoundaryExhaustion.Main,
    `JainFirst.Unconditional.RootedBoundaryExhaustion.Check]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RootedBoundaryExhaustion.ordinary_admissible_actual_index_two,
      `JainFirst.Unconditional.RootedBoundaryExhaustion.SourceIndex, "theorem"),
    (`JainFirst.Unconditional.RootedBoundaryExhaustion.trine_admissible_actual_index_two,
      `JainFirst.Unconditional.RootedBoundaryExhaustion.SourceIndex, "theorem"),
    (`JainFirst.Unconditional.RootedBoundaryExhaustion.AnchoredUnaryBoundaryExhaustion,
      `JainFirst.Unconditional.RootedBoundaryExhaustion.Main, "definition"),
    (`JainFirst.Unconditional.RootedBoundaryExhaustion.ordinary_anchored_given_boundary_is_face,
      `JainFirst.Unconditional.RootedBoundaryExhaustion.Main, "theorem"),
    (`JainFirst.Unconditional.RootedBoundaryExhaustion.trine_anchored_given_boundary_is_face,
      `JainFirst.Unconditional.RootedBoundaryExhaustion.Main, "theorem"),
    (`JainFirst.Unconditional.RootedBoundaryExhaustion.Check.selected_packet_anchored_given_boundary,
      `JainFirst.Unconditional.RootedBoundaryExhaustion.Check, "theorem")]
  unless owners.size == 3 do
    throwError "Rooted given-boundary exhaustion audit requires three implementation owners"
  unless required.size == 6 do
    throwError "Rooted given-boundary exhaustion audit requires six public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 5 do
    throwError "Rooted given-boundary exhaustion audit requires five public theorems"
  unless (required.filter (fun row ↦ row.2.2 == "definition")).size == 1 do
    throwError "Rooted given-boundary exhaustion audit requires one public definition"
  unless (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 do
    throwError "Rooted given-boundary exhaustion audit requires no public inductive heads"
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
      throwError m!"Duplicate rooted given-boundary exhaustion implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing rooted given-boundary exhaustion implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Rooted given-boundary exhaustion owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Rooted given-boundary exhaustion owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Rooted given-boundary exhaustion owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.RootedBoundaryExhaustion." then
      unless owners.contains imp.module do
        throwError m!"Imported rooted given-boundary exhaustion source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate rooted given-boundary exhaustion required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required rooted given-boundary exhaustion head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported rooted given-boundary exhaustion public head: {name}"
    if isPrivateName name then
      throwError m!"Required rooted given-boundary exhaustion public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required rooted given-boundary exhaustion head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required rooted given-boundary exhaustion head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required rooted given-boundary exhaustion head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required rooted given-boundary exhaustion head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required rooted given-boundary exhaustion head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"ROOTED_BOUNDARY_EXHAUSTION_PUBLIC {row.compress}"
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
      throwError m!"Rooted given-boundary exhaustion actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Rooted given-boundary exhaustion actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive rooted given-boundary exhaustion axiom in {name}: {axiomName}"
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
      logInfo m!"ROOTED_BOUNDARY_EXHAUSTION_AXIOMS {row.compress}"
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
    logInfo m!"ROOTED_BOUNDARY_EXHAUSTION_ORIGIN {summary.compress}"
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
  logInfo m!"ROOTED_BOUNDARY_EXHAUSTION_TOTAL {summary.compress}"
