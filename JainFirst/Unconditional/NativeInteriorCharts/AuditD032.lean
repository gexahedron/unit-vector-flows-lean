module

public import JainFirst.Unconditional.NativeInteriorCharts.BaseForwardPhysicalCore
public import JainFirst.Unconditional.NativeInteriorCharts.BaseRank
public import JainFirst.Unconditional.NativeInteriorCharts.BaseRankUpper
public import JainFirst.Unconditional.NativeInteriorCharts.BaseSlice
public import JainFirst.Unconditional.NativeInteriorCharts.BaseStratum
public import JainFirst.Unconditional.NativeInteriorCharts.ChartIndex
public import JainFirst.Unconditional.NativeInteriorCharts.ClassOpen
public import JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032
public import JainFirst.Unconditional.NativeInteriorCharts.LocalDimension
public import JainFirst.Unconditional.NativeInteriorCharts.OpenChart
public import JainFirst.Unconditional.NativeInteriorCharts.Ordinary
public import JainFirst.Unconditional.NativeInteriorCharts.ProperSlice
public import JainFirst.Unconditional.NativeInteriorCharts.ProperStratum
public import JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineChart
public import JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum
public import JainFirst.Unconditional.NativeInteriorCharts.Selected
public import JainFirst.Unconditional.NativeInteriorCharts.StageClass
public import JainFirst.Unconditional.NativeInteriorCharts.StratumTransport
import all JainFirst.Unconditional.NativeInteriorCharts.BaseForwardPhysicalCore
import all JainFirst.Unconditional.NativeInteriorCharts.BaseRank
import all JainFirst.Unconditional.NativeInteriorCharts.BaseRankUpper
import all JainFirst.Unconditional.NativeInteriorCharts.BaseSlice
import all JainFirst.Unconditional.NativeInteriorCharts.BaseStratum
import all JainFirst.Unconditional.NativeInteriorCharts.ChartIndex
import all JainFirst.Unconditional.NativeInteriorCharts.ClassOpen
import all JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032
import all JainFirst.Unconditional.NativeInteriorCharts.LocalDimension
import all JainFirst.Unconditional.NativeInteriorCharts.OpenChart
import all JainFirst.Unconditional.NativeInteriorCharts.Ordinary
import all JainFirst.Unconditional.NativeInteriorCharts.ProperSlice
import all JainFirst.Unconditional.NativeInteriorCharts.ProperStratum
import all JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineChart
import all JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum
import all JainFirst.Unconditional.NativeInteriorCharts.Selected
import all JainFirst.Unconditional.NativeInteriorCharts.StageClass
import all JainFirst.Unconditional.NativeInteriorCharts.StratumTransport
import Lean

/-! Exhaustive audit of the original native one-dimensional stratum contribution.
Every declaration from all 18 actual implementation origins is checked, including
private and generated declarations. Required public heads retain their kernel
kind, exact module origin and complete exported type. Every defining public body,
including the three full-index-two strata and the retained selected application,
is printed in full. The ordinary structure constructor and its projections are
explicitly required so its complete contract remains reviewable. Named local
instances are also explicit required public heads; their local instance scope
does not exempt their defining declarations from the exported-origin audit.
The three Prop-valued instances have theorem declarations in Lean's environment;
their complete proof bodies remain required alongside all 15 definition bodies.

This audit certifies recursive axiom hygiene and records actual elaborated types;
mathematical acceptance of the original blueprint action is a separate review.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.NativeInteriorCharts.BaseForwardPhysicalCore,
    `JainFirst.Unconditional.NativeInteriorCharts.BaseRank,
    `JainFirst.Unconditional.NativeInteriorCharts.BaseRankUpper,
    `JainFirst.Unconditional.NativeInteriorCharts.BaseSlice,
    `JainFirst.Unconditional.NativeInteriorCharts.BaseStratum,
    `JainFirst.Unconditional.NativeInteriorCharts.ChartIndex,
    `JainFirst.Unconditional.NativeInteriorCharts.ClassOpen,
    `JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032,
    `JainFirst.Unconditional.NativeInteriorCharts.LocalDimension,
    `JainFirst.Unconditional.NativeInteriorCharts.OpenChart,
    `JainFirst.Unconditional.NativeInteriorCharts.Ordinary,
    `JainFirst.Unconditional.NativeInteriorCharts.ProperSlice,
    `JainFirst.Unconditional.NativeInteriorCharts.ProperStratum,
    `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineChart,
    `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum,
    `JainFirst.Unconditional.NativeInteriorCharts.Selected,
    `JainFirst.Unconditional.NativeInteriorCharts.StageClass,
    `JainFirst.Unconditional.NativeInteriorCharts.StratumTransport]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.NativeInteriorCharts.stripPoint_mem_stage_native_class_subspace, `JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.properStageFullIndexTwoClassHomeomorph_apply_original, `JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.properStageFullIndexTwoClassHomeomorph_symm_apply_original, `JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.baseStageFullIndexTwoClassHomeomorph_apply_original, `JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.baseStageFullIndexTwoClassHomeomorph_symm_apply_original, `JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retainedTrineFullIndexTwoClassHomeomorph_symm_apply_original, `JainFirst.Unconditional.NativeInteriorCharts.ConsumerD032, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.baseLocalFullnessManifold, `JainFirst.Unconditional.NativeInteriorCharts.BaseSlice, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.baseLocalFullnessExponent, `JainFirst.Unconditional.NativeInteriorCharts.BaseSlice, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.bo4BridgeFour, `JainFirst.Unconditional.NativeInteriorCharts.BaseForwardPhysicalCore, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.exists_forward_physicalCore_derivative_value, `JainFirst.Unconditional.NativeInteriorCharts.BaseForwardPhysicalCore, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.baseExterior_full_index_eq_retained_product, `JainFirst.Unconditional.NativeInteriorCharts.BaseRank, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.baseExterior_ker_finrank_le_retained_full_index, `JainFirst.Unconditional.NativeInteriorCharts.BaseRankUpper, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.base_stage_localInterval_iff_retained_full_index_two, `JainFirst.Unconditional.NativeInteriorCharts.BaseSlice, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.BaseStageFullIndexTwoClass, `JainFirst.Unconditional.NativeInteriorCharts.BaseStratum, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.base_stage_class_interval_iff_index_two, `JainFirst.Unconditional.NativeInteriorCharts.BaseStratum, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.baseStageFullIndexTwoClassHomeomorph, `JainFirst.Unconditional.NativeInteriorCharts.BaseStratum, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.localIntervalAt_zero_iff_full_index_two, `JainFirst.Unconditional.NativeInteriorCharts.ChartIndex, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.exists_close_native_full_class_eq, `JainFirst.Unconditional.NativeInteriorCharts.ClassOpen, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.unaryQuotient_moduliClass_eq_stripClass, `JainFirst.Unconditional.NativeInteriorCharts.ClassOpen, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.isOpen_nativeQuotient_class_fibre, `JainFirst.Unconditional.NativeInteriorCharts.ClassOpen, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.LocalOpenModel, `JainFirst.Unconditional.NativeInteriorCharts.LocalDimension, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.localOpenModel_real_iff_finrank_eq_one, `JainFirst.Unconditional.NativeInteriorCharts.LocalDimension, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.localOpenModel_of_actual_chart_composite, `JainFirst.Unconditional.NativeInteriorCharts.OpenChart, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.RetainedOrdinaryInteriorHomeomorphisms, `JainFirst.Unconditional.NativeInteriorCharts.Ordinary, "inductive"),
    (`JainFirst.Unconditional.NativeInteriorCharts.RetainedOrdinaryInteriorHomeomorphisms.mk, `JainFirst.Unconditional.NativeInteriorCharts.Ordinary, "constructor"),
    (`JainFirst.Unconditional.NativeInteriorCharts.RetainedOrdinaryInteriorHomeomorphisms.proper, `JainFirst.Unconditional.NativeInteriorCharts.Ordinary, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.RetainedOrdinaryInteriorHomeomorphisms.base, `JainFirst.Unconditional.NativeInteriorCharts.Ordinary, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retainedOrdinaryInteriorHomeomorphisms, `JainFirst.Unconditional.NativeInteriorCharts.Ordinary, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.proper_stage_localInterval_iff_selected_full_index_two, `JainFirst.Unconditional.NativeInteriorCharts.ProperSlice, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.ProperStageFullIndexTwoClass, `JainFirst.Unconditional.NativeInteriorCharts.ProperStratum, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.proper_stage_class_interval_iff_index_two, `JainFirst.Unconditional.NativeInteriorCharts.ProperStratum, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.properStageFullIndexTwoClassHomeomorph, `JainFirst.Unconditional.NativeInteriorCharts.ProperStratum, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_trine_realizedChart_of_actualIndex, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineChart, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_trine_localInterval_iff_actualIndex_two, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineChart, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_trine_native_class_subspace, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.isOpen_retained_trine_native_class_subspace, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.stripPoint_mem_retained_trine_native_class_subspace, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineActualFullIndexTwo, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_trine_representative_localInterval_iff_index_two, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineFullIndexTwoClass, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_trine_class_interval_iff_index_two, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retainedTrineFullIndexTwoClassHomeomorph, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retainedTrineFullIndexTwoClassHomeomorph_apply_original, `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retainedSelectedInteriorHomeomorphisms, `JainFirst.Unconditional.NativeInteriorCharts.Selected, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.stage_native_class_subspace, `JainFirst.Unconditional.NativeInteriorCharts.StageClass, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.isOpen_stage_native_class_subspace, `JainFirst.Unconditional.NativeInteriorCharts.StageClass, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.localOpenModel_homeomorph, `JainFirst.Unconditional.NativeInteriorCharts.StratumTransport, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.classwiseLocalIntervalHomeomorph, `JainFirst.Unconditional.NativeInteriorCharts.StratumTransport, "definition")]
  unless owners.size == 18 && required.size == 48 do
    throwError "Native interior-stratum implementation/public-head inventory changed"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 31 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 15 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 1 &&
      (required.filter (fun row ↦ row.2.2 == "constructor")).size == 1 do
    throwError "Native interior-stratum public-head kernel-kind inventory changed"
  let instanceProofBodies : Array Name := #[
    `JainFirst.Unconditional.NativeInteriorCharts.baseLocalFullnessManifold,
    `JainFirst.Unconditional.NativeInteriorCharts.baseLocalFullnessExponent,
    `JainFirst.Unconditional.NativeInteriorCharts.bo4BridgeFour]
  let contractBodies : Array Name := #[
    `JainFirst.Unconditional.NativeInteriorCharts.baseLocalFullnessManifold,
    `JainFirst.Unconditional.NativeInteriorCharts.baseLocalFullnessExponent,
    `JainFirst.Unconditional.NativeInteriorCharts.bo4BridgeFour,
    `JainFirst.Unconditional.NativeInteriorCharts.BaseStageFullIndexTwoClass,
    `JainFirst.Unconditional.NativeInteriorCharts.baseStageFullIndexTwoClassHomeomorph,
    `JainFirst.Unconditional.NativeInteriorCharts.LocalOpenModel,
    `JainFirst.Unconditional.NativeInteriorCharts.RetainedOrdinaryInteriorHomeomorphisms.proper,
    `JainFirst.Unconditional.NativeInteriorCharts.RetainedOrdinaryInteriorHomeomorphisms.base,
    `JainFirst.Unconditional.NativeInteriorCharts.retainedOrdinaryInteriorHomeomorphisms,
    `JainFirst.Unconditional.NativeInteriorCharts.ProperStageFullIndexTwoClass,
    `JainFirst.Unconditional.NativeInteriorCharts.properStageFullIndexTwoClassHomeomorph,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_trine_native_class_subspace,
    `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineActualFullIndexTwo,
    `JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineFullIndexTwoClass,
    `JainFirst.Unconditional.NativeInteriorCharts.retainedTrineFullIndexTwoClassHomeomorph,
    `JainFirst.Unconditional.NativeInteriorCharts.retainedSelectedInteriorHomeomorphisms,
    `JainFirst.Unconditional.NativeInteriorCharts.stage_native_class_subspace,
    `JainFirst.Unconditional.NativeInteriorCharts.classwiseLocalIntervalHomeomorph]
  unless contractBodies.size == 18 && instanceProofBodies.size == 3 do
    throwError "Native interior-stratum expanded-contract-body inventory changed"
  let mut seenInstanceProofBodies : Array Name := #[]
  for instanceName in instanceProofBodies do
    if seenInstanceProofBodies.contains instanceName then
      throwError m!"Duplicate native interior-stratum instance proof body: {instanceName}"
    seenInstanceProofBodies := seenInstanceProofBodies.push instanceName
    unless contractBodies.contains instanceName do
      throwError m!"Native interior-stratum instance proof lacks expanded body: {instanceName}"
  let mut seenContractBodies : Array Name := #[]
  for contractName in contractBodies do
    if seenContractBodies.contains contractName then
      throwError m!"Duplicate native interior-stratum contract body: {contractName}"
    seenContractBodies := seenContractBodies.push contractName
    let expectedKind := if instanceProofBodies.contains contractName then "theorem" else "definition"
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == expectedKind) do
      throwError m!"Native interior-stratum contract body is absent from its required kernel-kind inventory: {contractName}"
  for (name, _, kind) in required do
    if kind == "definition" || instanceProofBodies.contains name then
      unless contractBodies.contains name do
        throwError m!"Native interior-stratum required contract head lacks expanded body: {name}"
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
      throwError m!"Duplicate native-interior-stratum implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native-interior-stratum implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native-interior-stratum owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native-interior-stratum owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Native-interior-stratum owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeInteriorCharts." then
      unless owners.contains imp.module do
        throwError m!"Imported native-interior-stratum source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate native-interior-stratum required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required native-interior-stratum head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported native-interior-stratum public head: {name}"
    if isPrivateName name then
      throwError m!"Required native-interior-stratum public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required native-interior-stratum head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required native-interior-stratum head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required native-interior-stratum head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required native-interior-stratum head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required native-interior-stratum head has an open elaborated type: {name}"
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
        throwError m!"Incomplete native-interior-stratum public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"NATIVE_INTERIOR_D032_PUBLIC {row.compress}"
      if contractBodies.contains name then
        let body ← match info with
          | .defnInfo declaration =>
            if instanceProofBodies.contains name then
              throwError m!"Native interior-stratum named instance proof is not a theorem: {name}"
            pure declaration.value
          | .thmInfo declaration =>
            unless instanceProofBodies.contains name do
              throwError m!"Native interior-stratum theorem body is not an explicitly named instance proof: {name}"
            pure declaration.value
          | _ => throwError m!"Native interior-stratum contract head has no permitted body kind: {name}"
        if body.hasMVar || body.hasFVar || body.hasLooseBVars then
          throwError m!"Native interior-stratum contract head has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr body).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete native interior-stratum contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson (kindOf info)),
          ("body_kind", toJson (if instanceProofBodies.contains name then "instance_proof" else "definition")),
          ("body_fingerprint", toJson ((hash body).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"NATIVE_INTERIOR_D032_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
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
    if names.isEmpty then
      throwError m!"Native-interior-stratum actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Native-interior-stratum actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native-interior-stratum axiom in {name}: {axiomName}"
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
      logInfo m!"NATIVE_INTERIOR_D032_AXIOMS {row.compress}"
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
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_INTERIOR_D032_ORIGIN {summary.compress}"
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
    ("expanded_contract_bodies", toJson contractBodies.size),
    ("expanded_definition_bodies", toJson ((contractBodies.filter (fun name ↦ !instanceProofBodies.contains name)).size)),
    ("expanded_instance_proof_bodies", toJson instanceProofBodies.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_INTERIOR_D032_TOTAL {summary.compress}"
