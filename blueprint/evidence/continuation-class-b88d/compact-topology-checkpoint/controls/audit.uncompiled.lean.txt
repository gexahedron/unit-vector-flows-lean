module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelExistence
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalNeckReadback
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFrozenClassReadback
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteFilledLevels
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassSewing
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalReadyParentConvergence
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFiniteForestExcision
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConstructedForestConservation
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAllRootExteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationTarget
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationExistence
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelExistence
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalNeckReadback
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFrozenClassReadback
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteFilledLevels
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassSewing
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalReadyParentConvergence
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFiniteForestExcision
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConstructedForestConservation
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAllRootExteriorJunction
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationTarget
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationExistence
import all JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper
import Lean

/-! Exhaustive actual-origin audit of the compact topology contribution:
15 implementation origins and 45 explicit public declarations
(39 theorems and six definitions, including two Prop abbreviations).

Complete bodies are printed for all six public definitions and the named
private sameFullPaths definition. All fourteen authored private declarations
are mandatory by logical source name, actual owner and declaration kind.
Every private/generated declaration is still enumerated by actual module
origin, with complete types and recursive Std3 axiom checks. This stage
declares no structures or instances. Source, body and mathematical review
remain separate from compiler execution; no completed cut state, junction,
or conservation conclusion is supplied to the final family producers. -/

open Lean Elab Command

set_option Elab.async false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelExistence,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalNeckReadback,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFrozenClassReadback,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteFilledLevels,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassSewing,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalReadyParentConvergence,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFiniteForestExcision,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConstructedForestConservation,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAllRootExteriorJunction,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationTarget,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationExistence,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper
  ]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares, "definition"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelChords, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares, "definition"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.filled_eq_matchedLevelSquare, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare_labels, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare_full_chord_readback, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare_polygon_class, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.exists_same_original_matchedLevelChain, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelExistence, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelCoordinate, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks, "definition"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelCoordinate_data, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelContinuationPiece, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks, "definition"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelContinuationPiece_map, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelContinuationPiece_polygonClass, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_original_eventually_necks, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalNeckReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_packing_eventually_original_necks, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalNeckReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.coefficientNodeClass_eq_fixedPairNodeClass, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFrozenClassReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.coefficientNodeClass_eq_original_payload, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFrozenClassReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.coefficient_sum_eq_fixedPairBubbleClasses, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFrozenClassReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.filled_level_values_off_after_refinement, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_other_level_cuts_avoid_bounded_test, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_root_cut_shrinks_in_level, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_root_cuts_avoid_compact_test, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_compact_level_readback, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_state_level_values_away, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.RootExteriorJunctions, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteFilledLevels, "definition"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.RootExteriorJunctions.refine, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteFilledLevels, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.complete_state_whole_filled_levels, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteFilledLevels, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_complete_state_fixed_pair_class_conservation, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassSewing, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.ready_state_values_locally_uniform, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalReadyParentConvergence, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_complete_fixed_pair_cut_state, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFiniteForestExcision, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_completed_state_with_root_junctions, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConstructedForestConservation, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_forest_class_conservation_of_parent_junctions, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConstructedForestConservation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_root_exterior_junctions_after, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAllRootExteriorJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_root_exterior_junctions, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalAllRootExteriorJunction, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassConservationFor, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationTarget, "definition"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_matched_forest_conservation_of_parent_junctions, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationExistence, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_original_forest_class_conservation_on_actual_packing, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationExistence, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_original_forest_class_conservation_for, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationExistence, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.ordinary_compact_original_forest_class_conservation, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.selected_compact_original_forest_class_conservation, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.ordinary_to_selected_incoming_original_forest_class_conservation, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.selected_incoming_to_ordinary_original_forest_class_conservation, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_physical_original_forest_class_conservation, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_final_original_forest_class_conservation, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.ordinary_to_incoming_original_forest_class_conservation, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.incoming_to_ordinary_original_forest_class_conservation, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalConservationPaper, "theorem")
  ]
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare,
    `JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelChords,
    `JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelCoordinate,
    `JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelContinuationPiece,
    `JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.RootExteriorJunctions,
    `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassConservationFor
  ]
  let materialPrivate : Array (Name × Name) := #[
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.sameFullPaths, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks)
  ]
  let privateRequired : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBubbles.closedStrip_eqOn_of_eqOn_off_finite, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.central_filled_eq_same_matched_strip, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.escaping_filled_eq_same_matched_strip, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelCoordinate_order_readback, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.sameFullPaths, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks, "definition"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.sameFullPaths_map, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.sameFullPaths_polygonClass, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedLevelClocks, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.coefficientLabels_same_pair, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFrozenClassReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.frozenClass_eq_of_same_indexed_payload, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFrozenClassReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.level_physical_translate, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.realProd_dist_le_complex_dist, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_root_frontier, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.complete_frontier_root, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback, "theorem"),
    (`JainFirst.Unconditional.ContinuationLevelClass.compact_fixed_pair_square_retracts, `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalForestClassSewing, "theorem")
  ]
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
  -- Require every authored private head by its source identity and actual
  -- module, without guessing a compiler-generated private prefix.
  let mut seenPrivateRequired : Array Name := #[]
  for (sourceName, owner, expectedKind) in privateRequired do
    if seenPrivateRequired.contains sourceName then
      throwError m!"Duplicate compact topology private source identity: {sourceName}"
    seenPrivateRequired := seenPrivateRequired.push sourceName
    unless owners.contains owner do
      throwError m!"Unknown compact topology private-head owner: {owner}"
    let resolvedNames := fullEnv.constants.fold (init := #[]) fun acc name _ =>
      if privateToUserName name == sourceName then
        match fullEnv.getModuleIdxFor? name with
        | some idx =>
          if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
        | none => acc
      else acc
    unless resolvedNames.size == 1 do
      throwError m!"Compact topology private head must have one actual origin: {sourceName}"
    let name := resolvedNames[0]!
    unless isPrivateName name do
      throwError m!"Compact topology named private head is not private: {name}"
    let info := (fullEnv.find? name).get!
    unless kindOf info == expectedKind do
      throwError m!"Compact topology private head has the wrong kind: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Compact topology private head has an open type: {name}"
  for (sourceName, owner) in materialPrivate do
    unless privateRequired.any (fun row ↦
        row.1 == sourceName && row.2.1 == owner && row.2.2 == "definition") do
      throwError m!"Compact topology private material head absent from type inventory: {sourceName}"
  let mut seenContractNames : Array Name := #[]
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
      logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_TOPOLOGY_B88D_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        if seenContractNames.contains name then
          throwError m!"Duplicate compact topology material body: {name}"
        seenContractNames := seenContractNames.push name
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
          ("material_kind", toJson ("public" : String)),
          ("private", toJson (isPrivateName name)),
          ("type_fingerprint", toJson ((hash info.type).toNat)),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_TOPOLOGY_B88D_CONTRACT {contractRow.compress}"
  -- Resolve private declarations by their logical source name AND actual owner;
  -- never guess a compiler-generated private prefix.
  let printMaterialBody : Name → Name → List (String × Json) → CommandElabM Unit :=
      fun name owner extra => do
    let some info := fullEnv.find? name
      | throwError m!"Missing compact topology material definition: {name}"
    let .defnInfo declaration := info
      | throwError m!"Compact topology material body is not a definition: {name}"
    if declaration.value.hasMVar || declaration.value.hasFVar ||
        declaration.value.hasLooseBVars then
      throwError m!"Compact topology material definition has an open body: {name}"
    let renderedBody ← liftTermElabM do
      withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
    if renderedBody.contains '⋯' then
      throwError m!"Incomplete compact topology material definition body: {name}"
    let row := Json.mkObj (extra ++ [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("body_fingerprint", toJson ((hash declaration.value).toNat)),
      ("body", toJson renderedBody)])
    logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_TOPOLOGY_B88D_CONTRACT {row.compress}"
  for (sourceName, owner) in materialPrivate do
    unless owners.contains owner do
      throwError m!"Unknown compact topology private-body owner: {owner}"
    let resolvedNames := fullEnv.constants.fold (init := #[]) fun acc name _ =>
      if privateToUserName name == sourceName then
        match fullEnv.getModuleIdxFor? name with
        | some idx =>
          if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
        | none => acc
      else acc
    unless resolvedNames.size == 1 do
      throwError m!"Compact topology private body must have one actual origin: {sourceName}"
    let name := resolvedNames[0]!
    unless isPrivateName name do
      throwError m!"Compact topology named private body is not private: {name}"
    if seenContractNames.contains name then
      throwError m!"Duplicate compact topology material body: {name}"
    seenContractNames := seenContractNames.push name
    printMaterialBody name owner [
      ("material_kind", toJson ("named_private" : String)),
      ("source_name", toJson sourceName.toString)]
  unless seenContractNames.size ==
      contractDefinitions.size + materialPrivate.size do
    throwError "Compact topology material body coverage is incomplete"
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
      logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_TOPOLOGY_B88D_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_TOPOLOGY_B88D_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_LEVEL_CLASS_COMPACT_TOPOLOGY_B88D_TOTAL {summary.compress}"
