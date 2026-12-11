module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCompactPlaneOccupiedUniform
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedOccupiedUniform
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAttachmentAtom
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedVacantWholeMark
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalCompactPlaneOccupiedUniform
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedOccupiedUniform
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneReadoutSources
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneVacantWholeMark
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAttachmentAtom
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedVacantWholeMark
import Lean

/-! Exhaustive actual-origin audit of the compact original-comparison adapters.
Seven explicit implementation origins and eighteen public theorem heads are
checked, together with the two private source helpers and every generated
declaration. The actual compact maps, strict clocks, occupied and vacant
readouts, graph inputs and attachment-atom witnesses remain source-bound.
The seven-source stage does not by itself assert final forest class assembly.
Only propext, Classical.choice and Quot.sound are allowed. Complete compiled
types and recursive axioms are printed; independent source, contract and
executable-evidence review remain required before acceptance. -/

open Lean Elab Command

set_option Elab.async false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationLevelClass.OriginalCompactPlaneOccupiedUniform,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedOccupiedUniform,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneReadoutSources,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneVacantWholeMark,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAttachmentAtom,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedVacantWholeMark]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBubbles.compact_local_datum_native_plane_open_windows, `JainFirst.Unconditional.ContinuationLevelClass.OriginalCompactPlaneOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_selected_ordered_plane_ghosts_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.OriginalCompactPlaneOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_actual_ordered_plane_ghosts_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.OriginalCompactPlaneOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_selected_occupied_boundary_lens_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_selected_ordered_boundary_ghosts_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.ghosts_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedOccupiedUniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_original_plane_readout_with_sources_of_actual_maximality, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneReadoutSources, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_central_identity_graph_input, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_signed_identity_graph_input, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_all_site_identity_graph_input, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.identity_graph_input, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_identity_selected_disc_closure, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_selected_ordered_plane_vacant_whole_mark, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_actual_native_packed_plane_fixed_clean_mass, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_actual_ordered_plane_vacant_whole_mark, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.descendant_of_original_attachment_atom, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAttachmentAtom, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.compact_selected_vacant_half_annuli_whole_mark, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedVacantWholeMark, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.vacant_half_annuli_whole_mark, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedVacantWholeMark, "theorem")]
  let contractDefinitions : Array Name := #[]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation level-class contract definition absent from inventory: {contractName}"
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
      throwError m!"Duplicate continuation-level-class implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-level-class implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-level-class owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-level-class owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-level-class owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationLevelClass." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-level-class source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-level-class required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-level-class head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-level-class public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-level-class public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-level-class head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-level-class head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-level-class head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-level-class head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-level-class head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        -- Keep readable notation, but print every proof term and binder type.
        -- Reject any remaining finite-budget omission below.
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete continuation-level-class public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_B88D_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation level-class contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation level-class contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation level-class contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_B88D_CONTRACT {contractRow.compress}"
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
      throwError m!"Continuation-level-class actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-level-class actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-level-class axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Actual-origin declaration has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete actual-origin declaration type rendering: {name}"
      let row := Json.mkObj [
        ("type", toJson renderedType),
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_B88D_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_B88D_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_B88D_TOTAL {summary.compress}"
