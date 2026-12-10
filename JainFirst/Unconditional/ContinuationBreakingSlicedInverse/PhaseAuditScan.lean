module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseFinite
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseFinite
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients
import Lean

/-! Exhaustive actual-origin and recursive standard-axiom audit.
Every implementation declaration is inspected, including private and generated
constants. All source-declared public heads must retain their exact origin and
kind; their complete types and contract-definition bodies are printed. New axioms,
unsafe or partial declarations, and recursive dependencies outside `propext`,
`Classical.choice`, and `Quot.sound` are rejected. The complete transcript is
compiler evidence for these phase estimates and geometric attachment implications, not full native inverse closure. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseFinite,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.InteriorPhaseTest.exists_uniform_neckScaled_ambient_bound_of_norm_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound, "theorem"),
    (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.InteriorPhaseTest.exists_uniform_neckScaled_source_bound_of_norm_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound, "theorem"),
    (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.InteriorPhaseTest.exists_uniform_neckScaled_source_bound_isometries, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound, "theorem"),
    (`JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.InteriorPhaseTest.exists_uniform_source_decay_bound_isometries, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.continuousLinearMap_eq_of_region, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.sourceFunctional_apply_shifted_tube, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.reference_inverse_readback_of_full_ball, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalFunctional_eq_sourceFunctional_of_full_ball, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalFunctional_eq_sourceFunctional_of_reference_tube, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_uniform_neckScaled_physicalFunctional_bound, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_uniform_physicalFunctional_decay_bound, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseAttachment, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalDirectionalSource, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalPatchedColumn, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalDirectionalSource_value_ae, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalPatchedColumn_value_ae, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_physicalPatchedColumn_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.scaled_phase_physicalPatchedColumn, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalPatchedColumn_cross_phase_zero, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumn, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.phaseColumnDensity, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.continuous_phaseColumnDensity, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.hasCompactSupport_phaseColumnDensity, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.integral_phaseColumnDensity, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.abs_phaseColumnWeightedMoment_sub_one_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.negative_physicalPatchedColumn_phase_error, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.positive_physicalPatchedColumn_phase_error, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_phaseColumn_support_radius, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.negative_physicalPatchedColumn_phase_tendsto_one, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.positive_physicalPatchedColumn_phase_tendsto_one, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_common_physicalPhase_bounds, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseFinite, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.negative_retained_collar_data, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.positive_retained_collar_data, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.negative_retained_preglue_plateau, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.positive_retained_preglue_plateau, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauData, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalPatchedColumnMap, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_physicalPatchedColumnMap, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_comp_physicalPatchedColumnMap, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_scaled_phase_comp_physicalPatchedColumnMap_sub_id, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.negative_physicalPatchedColumnMap_phase_error, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.positive_physicalPatchedColumnMap_phase_error, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.continuation_coefficients_eq_pair_of_exact, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.continuation_fibreDerivatives_eq_pair_of_exact, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.continuation_firstJet_eq_pair_of_exact_neighborhood, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.negative_retained_preglue_coefficients, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.positive_retained_preglue_coefficients, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.negative_retained_preglue_firstJet, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.positive_retained_preglue_firstJet, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients, "theorem")]
  unless owners.size == 8 && required.size == 46 do
    throwError "Continuation native-phase source/public-head inventory changed"
  let contractDefinitions : Array Name := #[`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalDirectionalSource, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalPatchedColumn, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.phaseColumnDensity, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.physicalPatchedColumnMap]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation native phase contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-native-phase implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-native-phase implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-sliced-inverse owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-sliced-inverse owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-sliced-inverse owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationBreakingSlicedInverse." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-native-phase source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-native-phase required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-native-phase head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-native-phase public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-native-phase public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-native-phase head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-native-phase head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-native-phase head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-native-phase head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-native-phase head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-native-phase public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_NATIVE_PHASE_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation native phase contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation native phase contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation sliced inverse contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_NATIVE_PHASE_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Group once by the compiler's recorded origin. Namespace matching would
  -- omit private and generated declarations and is deliberately not used.
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    unless names.size >= (required.filter (fun row ↦ row.2.1 == owner)).size do
      throwError m!"Incomplete continuation native-phase origin inventory for {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-sliced-inverse actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let info := (fullEnv.find? name).get!
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in continuation-native-phase: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial continuation-native-phase declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open actual-origin continuation-native-phase type: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-native-phase axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("unsafe", toJson info.isUnsafe),
        ("partial", toJson info.isPartial),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CONTINUATION_NATIVE_PHASE_AXIOMS {row.compress}"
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
      ("required_constructors", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "constructor")).size)),
      ("contract_definitions", toJson ((contractDefinitions.filter (fun n ↦ moduleRequired.any (fun row ↦ row.1 == n))).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CONTINUATION_NATIVE_PHASE_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("required_constructors", toJson ((required.filter (fun row ↦ row.2.2 == "constructor")).size)),
    ("contract_definitions", toJson contractDefinitions.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_NATIVE_PHASE_TOTAL {summary.compress}"
