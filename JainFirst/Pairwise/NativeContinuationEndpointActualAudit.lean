module

public import JainFirst.Pairwise.NativeContinuationEndpointRelativeCaps
public import JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn
public import JainFirst.Pairwise.NativeContinuationEndpointActualSewing
public import JainFirst.Pairwise.NativeContinuationEndpointActualCaps
public import JainFirst.Pairwise.NativeContinuationEndpointActualChain
public import JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication
public import JainFirst.Pairwise.NativeContinuationEndpointRelativeApplication
import all JainFirst.Pairwise.NativeContinuationEndpointRelativeCaps
import all JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn
import all JainFirst.Pairwise.NativeContinuationEndpointActualSewing
import all JainFirst.Pairwise.NativeContinuationEndpointActualCaps
import all JainFirst.Pairwise.NativeContinuationEndpointActualChain
import all JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication
import all JainFirst.Pairwise.NativeContinuationEndpointRelativeApplication
import Lean

/-!
# Exhaustive origin and recursive-axiom audit of the actual endpoint attachments

The actual source module owns each audited declaration, including private and
generated declarations. Required public heads must retain their literal origin,
export status and source-declared kind. Only the standard three recursive
axioms are permitted. This checks exact imported sources, not a broader
continuation class, Maslov or energy action.
-/

open Lean Elab Command

run_cmd do
  IO.eprintln "ENDPOINT_CAPS_AUDIT_PROGRESS imported"
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeContinuationEndpointRelativeCaps,
    `JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn,
    `JainFirst.Pairwise.NativeContinuationEndpointActualSewing,
    `JainFirst.Pairwise.NativeContinuationEndpointActualCaps,
    `JainFirst.Pairwise.NativeContinuationEndpointActualChain,
    `JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication,
    `JainFirst.Pairwise.NativeContinuationEndpointRelativeApplication]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_negative_tail,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeCaps, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock_positive_tail,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_fullEndpointCaps_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.SewnReadbacks,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.sewn_readbacks,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.negativeSewnArea,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.positiveSewnArea,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.sewn_area_tendsto,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.exists_small_sewn_area_cuts,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_smallSewnEndpointCaps_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeSewn, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredSquare,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredSquare_eq_endpointSewnPath,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredSquare_flattened,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredSquare_output,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredSquare_input,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnPhysicalMap,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contMDiff_actualSewnPhysicalMap,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnPhysicalMap_readback,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWindow,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.contMDiff_actualSewnWindow,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWindow_readback,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWindow_left,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWindow_right,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWindow_upper,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWindow_lower_mem,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWindow_upper_mem,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnParameterHomotopy,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.continuous_actualSewnParameterHomotopy,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnParameterHomotopy_start,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnParameterHomotopy_finish,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnParameterHomotopy_lower,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnParameterHomotopy_upper,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnSquareHomotopy,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnSquareHomotopy_readbacks,
      `JainFirst.Pairwise.NativeContinuationEndpointActualSewing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sewnEndpointCapAtPaths_actualCollaredSquare,
      `JainFirst.Pairwise.NativeContinuationEndpointActualCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sewnEndpointCapAtPaths_matches_window_left,
      `JainFirst.Pairwise.NativeContinuationEndpointActualCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sewnEndpointCapAtPaths_matches_window_right,
      `JainFirst.Pairwise.NativeContinuationEndpointActualCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.ActualSewnCapReadbacks,
      `JainFirst.Pairwise.NativeContinuationEndpointActualCaps, "inductive"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.actual_sewn_readbacks,
      `JainFirst.Pairwise.NativeContinuationEndpointActualCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.actual_window_seams,
      `JainFirst.Pairwise.NativeContinuationEndpointActualCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.actual_sewn_readbacks,
      `JainFirst.Pairwise.NativeContinuationEndpointActualCaps, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.actual_window_seams,
      `JainFirst.Pairwise.NativeContinuationEndpointActualCaps, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.squareEndBoundary,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.signedSquareClass_boundary_eq,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.squareEndBoundary_congr,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.squareSides,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.smoothSquareRestriction,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "inductive"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.negativeSquare,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.windowSquare,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.positiveSquare,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.ambientChain,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.labelledSides,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.polygonClass,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "definition"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.polygonClass_eq_ofChains,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "theorem"),
    (`JainFirst.Pairwise.NativeContinuationEndpointChain.SmoothCappedWindow.polygonClass_boundary,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChain, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.cappedWindow_centres,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.cappedWindow_centres,
      `JainFirst.Pairwise.NativeContinuationEndpointActualChainApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_actualCappedWindows_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_actualCappedWindows_of_originalPacketWeight,
      `JainFirst.Pairwise.NativeContinuationEndpointRelativeApplication, "theorem")]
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
      throwError m!"Duplicate actual continuation endpoint-cap implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing actual continuation endpoint-cap implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Actual continuation endpoint-cap owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Actual continuation endpoint-cap owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Actual continuation endpoint-cap owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Pairwise.NativeContinuationEndpoint" then
      unless owners.contains imp.module do
        throwError m!"Imported actual continuation endpoint-cap source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate actual continuation endpoint-cap required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required actual continuation endpoint-cap head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported actual continuation endpoint-cap public head: {name}"
    if isPrivateName name then
      throwError m!"Required actual continuation endpoint-cap public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required actual continuation endpoint-cap head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required actual continuation endpoint-cap head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required actual continuation endpoint-cap head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required actual continuation endpoint-cap head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required actual continuation endpoint-cap head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"ACTUAL_CONTINUATION_ENDPOINT_CAPS_PUBLIC {row.compress}"
  IO.eprintln "ENDPOINT_CAPS_AUDIT_PROGRESS public_heads_checked"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  -- Enumerate the complete environment once, retaining the exact actual owner
  -- beside every owned name. Repeated full scans fault unrelated imported
  -- declarations back into memory; the per-origin checks below are unchanged.
  let ownedNames := fullEnv.constants.fold (init := (#[] : Array (Name × Name)))
    fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if owners.contains owner then acc.push (owner, name) else acc
  IO.eprintln s!"ENDPOINT_CAPS_AUDIT_PROGRESS origins_enumerated {ownedNames.size}"
  for owner in owners do
    let names := ((ownedNames.filter (fun row ↦ row.1 == owner)).map Prod.snd).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Actual continuation endpoint-cap actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Actual continuation endpoint-cap actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive actual continuation endpoint-cap axiom in {name}: {axiomName}"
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
      logInfo m!"ACTUAL_CONTINUATION_ENDPOINT_CAPS_AXIOMS {row.compress}"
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
    logInfo m!"ACTUAL_CONTINUATION_ENDPOINT_CAPS_ORIGIN {summary.compress}"
    IO.eprintln s!"ENDPOINT_CAPS_AUDIT_PROGRESS owner_checked {owner}"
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
  logInfo m!"ACTUAL_CONTINUATION_ENDPOINT_CAPS_TOTAL {summary.compress}"
