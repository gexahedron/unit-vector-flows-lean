module

public import JainFirst.Pairwise.NativeContinuationEndpointActualChainArea
public import JainFirst.Pairwise.NativeContinuationEndpointActualWindowArea
public import JainFirst.Pairwise.NativeContinuationEndpointActualArea
public import JainFirst.Pairwise.NativeContinuationEndpointActualAreaApplication
import all JainFirst.Pairwise.NativeContinuationEndpointActualChainArea
import all JainFirst.Pairwise.NativeContinuationEndpointActualWindowArea
import all JainFirst.Pairwise.NativeContinuationEndpointActualArea
import all JainFirst.Pairwise.NativeContinuationEndpointActualAreaApplication
import Lean

/-!
# Exhaustive origin and recursive-axiom audit of actual endpoint corrections

The four implementation origins are inventoried exhaustively, including
private and generated declarations. Every explicit public head must retain
its literal origin, export status and source-declared kind. This audit
checks the same physical strip, collar and cap-chain correction sources;
whole-strip class identification remains a separate action.
-/

open Lean Elab Command

run_cmd do
  IO.eprintln "ENDPOINT_AREA_AUDIT_PROGRESS imported"
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeContinuationEndpointActualChainArea,
    `JainFirst.Pairwise.NativeContinuationEndpointActualWindowArea,
    `JainFirst.Pairwise.NativeContinuationEndpointActualArea,
    `JainFirst.Pairwise.NativeContinuationEndpointActualAreaApplication]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.integrationIntCochain_ambientChain,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChainArea, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.integrationIntCochain_ambientChain_sub_window,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChainArea, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.abs_integrationIntCochain_ambientChain_sub_window_lt,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChainArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.integral_planeAreaDensity_affine_transition_on_strip,
      `JainFirst.Pairwise.NativeContinuationEndpointActualWindowArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.integral_planeAreaDensity_affine_transition,
      `JainFirst.Pairwise.NativeContinuationEndpointActualWindowArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.integral_planeAreaDensity_actualSewnWindow,
      `JainFirst.Pairwise.NativeContinuationEndpointActualWindowArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.integral_nativeArea_actualSewnWindow,
      `JainFirst.Pairwise.NativeContinuationEndpointActualWindowArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualStripAndCollarArea,
      `JainFirst.Pairwise.NativeContinuationEndpointActualArea, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.chain_area_correction,
      `JainFirst.Pairwise.NativeContinuationEndpointActualArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.abs_chain_area_correction_lt,
      `JainFirst.Pairwise.NativeContinuationEndpointActualArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.chain_area_correction,
      `JainFirst.Pairwise.NativeContinuationEndpointActualArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.abs_chain_area_correction_lt,
      `JainFirst.Pairwise.NativeContinuationEndpointActualArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.chain_area_correction_tendsto,
      `JainFirst.Pairwise.NativeContinuationEndpointActualAreaApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.chain_area_correction_tendsto,
      `JainFirst.Pairwise.NativeContinuationEndpointActualAreaApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_endpointCorrection_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointActualAreaApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_endpointCorrection_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointActualAreaApplication, "theorem")]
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
      throwError m!"Duplicate actual continuation endpoint-area implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing actual continuation endpoint-area implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Actual continuation endpoint-area owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Actual continuation endpoint-area owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Actual continuation endpoint-area owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Pairwise.NativeContinuationEndpoint" then
      unless owners.contains imp.module do
        throwError m!"Imported actual continuation endpoint-area source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate actual continuation endpoint-area required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required actual continuation endpoint-area head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported actual continuation endpoint-area public head: {name}"
    if isPrivateName name then
      throwError m!"Required actual continuation endpoint-area public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required actual continuation endpoint-area head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required actual continuation endpoint-area head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required actual continuation endpoint-area head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required actual continuation endpoint-area head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required actual continuation endpoint-area head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"ACTUAL_CONTINUATION_ENDPOINT_AREA_PUBLIC {row.compress}"
  IO.eprintln "ENDPOINT_AREA_AUDIT_PROGRESS public_heads_checked"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  -- Keep the exact actual-origin domain while scanning the full environment once.
  let ownedNames := fullEnv.constants.fold (init := (#[] : Array (Name × Name)))
    fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if owners.contains owner then acc.push (owner, name) else acc
  IO.eprintln s!"ENDPOINT_AREA_AUDIT_PROGRESS origins_enumerated {ownedNames.size}"
  for owner in owners do
    let names := ((ownedNames.filter (fun row ↦ row.1 == owner)).map Prod.snd).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Actual continuation endpoint-area actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Actual continuation endpoint-area actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive actual continuation endpoint-area axiom in {name}: {axiomName}"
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
      logInfo m!"ACTUAL_CONTINUATION_ENDPOINT_AREA_AXIOMS {row.compress}"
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
    logInfo m!"ACTUAL_CONTINUATION_ENDPOINT_AREA_ORIGIN {summary.compress}"
    IO.eprintln s!"ENDPOINT_AREA_AUDIT_PROGRESS owner_checked {owner}"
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
  logInfo m!"ACTUAL_CONTINUATION_ENDPOINT_AREA_TOTAL {summary.compress}"
