module

public import JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryGeometry
public import JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryNative
public import JainFirst.Unconditional.DiscPhysicalEquation.Ordinary
public import JainFirst.Unconditional.DiscPhysicalEquation.Trine
public import JainFirst.Unconditional.DiscPhysicalEquation.Consumer
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity
import all JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryGeometry
import all JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryNative
import all JainFirst.Unconditional.DiscPhysicalEquation.Ordinary
import all JainFirst.Unconditional.DiscPhysicalEquation.Trine
import all JainFirst.Unconditional.DiscPhysicalEquation.Consumer
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity
import Lean

/-! Exhaustive actual-origin and standard-three-axiom audit of the original
disc physical equation. Every private/generated declaration in all five new
origins and the credited existing local-S origin is checked. All eleven public
heads retain their full closed elaborated types. This does not construct
corrections or discharge the inherited smoothness action. -/

set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryGeometry,
    `JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryNative,
    `JainFirst.Unconditional.DiscPhysicalEquation.Ordinary,
    `JainFirst.Unconditional.DiscPhysicalEquation.Trine,
    `JainFirst.Unconditional.DiscPhysicalEquation.Consumer,
    `JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.DiscPhysicalEquation.ordinary_tube_coefficient_domain,
      `JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryGeometry, "theorem"),
    (`JainFirst.Unconditional.DiscPhysicalEquation.ordinary_tube_coordinate_smooth,
      `JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryGeometry, "theorem"),
    (`JainFirst.Unconditional.DiscPhysicalEquation.ordinary_tube_background_smooth,
      `JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryGeometry, "theorem"),
    (`JainFirst.Unconditional.DiscPhysicalEquation.ordinary_tube_pair_geometry,
      `JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryGeometry, "theorem"),
    (`JainFirst.Unconditional.DiscPhysicalEquation.ordinary_native_zero_equation,
      `JainFirst.Unconditional.DiscPhysicalEquation.OrdinaryNative, "theorem"),
    (`JainFirst.Unconditional.DiscPhysicalEquation.ordinary_regional_zero_equation,
      `JainFirst.Unconditional.DiscPhysicalEquation.Ordinary, "theorem"),
    (`JainFirst.Unconditional.DiscPhysicalEquation.localS_regional_zero_equation,
      `JainFirst.Unconditional.DiscPhysicalEquation.Trine, "theorem"),
    (`JainFirst.Unconditional.DiscPhysicalEquation.Consumer.original_ordinary_correction_maps_equation,
      `JainFirst.Unconditional.DiscPhysicalEquation.Consumer, "theorem"),
    (`JainFirst.Unconditional.DiscPhysicalEquation.Consumer.original_trine_correction_maps_equation,
      `JainFirst.Unconditional.DiscPhysicalEquation.Consumer, "theorem"),
    (`JainFirst.Unconditional.DiscPhysicalEquation.Consumer.original_empty_stage_zero_equation,
      `JainFirst.Unconditional.DiscPhysicalEquation.Consumer, "theorem"),
    (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_regular,
      `JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity, "theorem")]
  unless owners.size == 6 && required.size == 11 do
    throwError "Disc physical equation must audit six origins and eleven complete public heads"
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
      throwError m!"Duplicate disc physical-equation implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc physical-equation implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Disc physical-equation owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Disc physical-equation owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Disc physical-equation owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.DiscPhysicalEquation." then
      unless owners.contains imp.module do
        throwError m!"Imported disc physical-equation source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate disc physical-equation required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required disc physical-equation head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported disc physical-equation public head: {name}"
    if isPrivateName name then
      throwError m!"Required disc physical-equation public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required disc physical-equation head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required disc physical-equation head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required disc physical-equation head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required disc physical-equation head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required disc physical-equation head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let failedRenderMarkers : Array String := #[
        "failed to pretty print", "maximum recursion depth", "maximum number of steps",
        "<error", "[Error", "sorryAx", "?m.", "?u.", "..."]
      if renderedType.contains '⋯' || renderedType.contains '…' ||
          failedRenderMarkers.any (fun marker ↦ (renderedType.splitOn marker).length != 1) then
        throwError m!"Incomplete disc physical-equation public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"DISC_PHYSICAL_EQUATION_PUBLIC {row.compress}"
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
      throwError m!"Disc physical-equation actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Disc physical-equation actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc physical-equation axiom in {name}: {axiomName}"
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
      logInfo m!"DISC_PHYSICAL_EQUATION_AXIOMS {row.compress}"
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
    logInfo m!"DISC_PHYSICAL_EQUATION_ORIGIN {summary.compress}"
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
  logInfo m!"DISC_PHYSICAL_EQUATION_TOTAL {summary.compress}"
