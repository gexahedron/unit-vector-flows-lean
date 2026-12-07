module

public import JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides
public import JainFirst.Pairwise.NativeContinuationEndpointInvariantArea
public import JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaBranes
public import JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaApplication
import all JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides
import all JainFirst.Pairwise.NativeContinuationEndpointInvariantArea
import all JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaBranes
import all JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaApplication
import Lean

/-!
# Exhaustive origin and recursive-axiom audit of continuation invariant area

All four implementation origins are inventoried, including private and generated
constants. The sixteen public heads retain their source-declared kind and origin.
Every recursive axiom must belong to the standard three. The generic chain
identity and actual native-family applications are both checked; this does not
certify the separate whole-strip class or cut-invariance obligations.
-/

open Lean Elab Command

run_cmd do
  IO.eprintln "INVARIANT_AREA_AUDIT_PROGRESS imported"
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides,
    `JainFirst.Pairwise.NativeContinuationEndpointInvariantArea,
    `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaBranes,
    `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaApplication]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.smoothSquareSideCurve,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.contMDiff_smoothSquareSideCurve,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.smoothSquareSideChain,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.smoothChainInclusion_smoothSquareSideChain,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.lowerSmoothChain,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.upperSmoothChain,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.nativeClassUnrelabel_signedSquare,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.nativeClassUnrelabel_polygonClass_eq_ofSmoothChains,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaSides, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.nativeClassAreaFamily_polygonClass_eq,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantArea, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.nativeClassAreaFamily_polygonClass_eq_integrals,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantArea, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.nativeClassAreaFamily_polygonClass_sub_window,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantArea, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointInvariantArea.pairArea_polygonClass_eq,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaBranes, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.fixedBoundaryArea,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaBranes, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.fixedBoundaryArea_polygonClass_eq,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaBranes, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_invariantAreaCorrection_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_invariantAreaCorrection_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointInvariantAreaApplication, "theorem")]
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
      throwError m!"Duplicate continuation invariant-area implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation invariant-area implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation invariant-area owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation invariant-area owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation invariant-area owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Pairwise.NativeContinuationEndpointInvariantArea" then
      unless owners.contains imp.module do
        throwError m!"Imported continuation invariant-area source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation invariant-area required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation invariant-area head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation invariant-area public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation invariant-area public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation invariant-area head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation invariant-area head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation invariant-area head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation invariant-area head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation invariant-area head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_INVARIANT_AREA_PUBLIC {row.compress}"
  IO.eprintln "INVARIANT_AREA_AUDIT_PROGRESS public_heads_checked"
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
  IO.eprintln s!"INVARIANT_AREA_AUDIT_PROGRESS origins_enumerated {ownedNames.size}"
  for owner in owners do
    let names := ((ownedNames.filter (fun row ↦ row.1 == owner)).map Prod.snd).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Continuation invariant-area actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation invariant-area actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation invariant-area axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_INVARIANT_AREA_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_INVARIANT_AREA_ORIGIN {summary.compress}"
    IO.eprintln s!"INVARIANT_AREA_AUDIT_PROGRESS owner_checked {owner}"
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
  logInfo m!"CONTINUATION_INVARIANT_AREA_TOTAL {summary.compress}"
