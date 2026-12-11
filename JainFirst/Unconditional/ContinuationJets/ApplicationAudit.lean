module

public import JainFirst.Unconditional.ContinuationJets.CentralRecovery
public import JainFirst.Unconditional.ContinuationJets.CentralFixed
public import JainFirst.Unconditional.ContinuationJets.CentralMoving
public import JainFirst.Unconditional.ContinuationJets.CentralPaperGeometry
public import JainFirst.Unconditional.ContinuationJets.CoherentFamilies
public import JainFirst.Unconditional.ContinuationJets.CompactApplication
public import JainFirst.Unconditional.ContinuationJets.EndpointEquation
public import JainFirst.Unconditional.ContinuationJets.EndpointJets
public import JainFirst.Unconditional.ContinuationJets.EndpointPaperGeometry
public import JainFirst.Unconditional.ContinuationJets.Paper
public import JainFirst.Unconditional.ContinuationJets.PaperClosedLabels
public import JainFirst.Unconditional.ContinuationJets.RetainedFamilies
import all JainFirst.Unconditional.ContinuationJets.CentralRecovery
import all JainFirst.Unconditional.ContinuationJets.CentralFixed
import all JainFirst.Unconditional.ContinuationJets.CentralMoving
import all JainFirst.Unconditional.ContinuationJets.CentralPaperGeometry
import all JainFirst.Unconditional.ContinuationJets.CoherentFamilies
import all JainFirst.Unconditional.ContinuationJets.CompactApplication
import all JainFirst.Unconditional.ContinuationJets.EndpointEquation
import all JainFirst.Unconditional.ContinuationJets.EndpointJets
import all JainFirst.Unconditional.ContinuationJets.EndpointPaperGeometry
import all JainFirst.Unconditional.ContinuationJets.Paper
import all JainFirst.Unconditional.ContinuationJets.PaperClosedLabels
import all JainFirst.Unconditional.ContinuationJets.RetainedFamilies
import Lean

/-! Exhaustive audit of the continuation physical-jets application.

The twelve new application origins are inspected, including private and
generated declarations. Required public heads retain their exact declared
kind and actual owner. Complete public types and all ten new definition
bodies expose the coherent-family hypotheses, literal native recovery and
all nine paper branches. Imported recovery and native-strip field types
are rendered separately; they are dependencies, not owned origins.

The original physical-jets core is an unchanged transitive dependency.
Every owned declaration is checked recursively against exactly Std3.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationJets.CentralRecovery,
    `JainFirst.Unconditional.ContinuationJets.CentralFixed,
    `JainFirst.Unconditional.ContinuationJets.CentralMoving,
    `JainFirst.Unconditional.ContinuationJets.CentralPaperGeometry,
    `JainFirst.Unconditional.ContinuationJets.CoherentFamilies,
    `JainFirst.Unconditional.ContinuationJets.CompactApplication,
    `JainFirst.Unconditional.ContinuationJets.EndpointEquation,
    `JainFirst.Unconditional.ContinuationJets.EndpointJets,
    `JainFirst.Unconditional.ContinuationJets.EndpointPaperGeometry,
    `JainFirst.Unconditional.ContinuationJets.Paper,
    `JainFirst.Unconditional.ContinuationJets.PaperClosedLabels,
    `JainFirst.Unconditional.ContinuationJets.RetainedFamilies]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationJets.nativeRecovery, `JainFirst.Unconditional.ContinuationJets.CentralRecovery, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.nativeRecovery_map, `JainFirst.Unconditional.ContinuationJets.CentralRecovery, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.fixed_native_jets_of_locallyUniformly, `JainFirst.Unconditional.ContinuationJets.CentralFixed, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.compact_native_jets_of_locallyUniformly, `JainFirst.Unconditional.ContinuationJets.CentralFixed, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.continuous_graph_transform_locallyUniformly, `JainFirst.Unconditional.ContinuationJets.CentralMoving, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.native_moving_jets_of_locallyUniformly, `JainFirst.Unconditional.ContinuationJets.CentralMoving, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.compact_native_jets_of_nondegenerateEnd, `JainFirst.Unconditional.ContinuationJets.CentralPaperGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.selected_moving_jets_of_locallyUniformly, `JainFirst.Unconditional.ContinuationJets.CentralPaperGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.PhysicalJetConvergence, `JainFirst.Unconditional.ContinuationJets.CoherentFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.CentralJetUpgrade, `JainFirst.Unconditional.ContinuationJets.CoherentFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.NegativeJetUpgrade, `JainFirst.Unconditional.ContinuationJets.CoherentFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.PositiveJetUpgrade, `JainFirst.Unconditional.ContinuationJets.CoherentFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.NegativeFamilyPhysicalJets, `JainFirst.Unconditional.ContinuationJets.CoherentFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.PositiveFamilyPhysicalJets, `JainFirst.Unconditional.ContinuationJets.CoherentFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.negativeFamilyPhysicalJets, `JainFirst.Unconditional.ContinuationJets.CoherentFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.positiveFamilyPhysicalJets, `JainFirst.Unconditional.ContinuationJets.CoherentFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.compactPhysicalJets_of_nondegenerateEnd, `JainFirst.Unconditional.ContinuationJets.CompactApplication, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.shifted_endpoint_graph_smooth, `JainFirst.Unconditional.ContinuationJets.EndpointEquation, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.shifted_endpoint_graph_equation, `JainFirst.Unconditional.ContinuationJets.EndpointEquation, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.shifted_endpoint_graph_local_equation, `JainFirst.Unconditional.ContinuationJets.EndpointEquation, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.negative_exact_endpoint_ray, `JainFirst.Unconditional.ContinuationJets.EndpointEquation, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.positive_exact_endpoint_ray, `JainFirst.Unconditional.ContinuationJets.EndpointEquation, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.negative_exact_endpoint_windows, `JainFirst.Unconditional.ContinuationJets.EndpointEquation, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.positive_exact_endpoint_windows, `JainFirst.Unconditional.ContinuationJets.EndpointEquation, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.endpoint_jets_of_locallyUniformly, `JainFirst.Unconditional.ContinuationJets.EndpointJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.negative_endpoint_jets, `JainFirst.Unconditional.ContinuationJets.EndpointJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.positive_endpoint_jets, `JainFirst.Unconditional.ContinuationJets.EndpointJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.compact_negative_endpoint_jets_of_nondegenerateEnd, `JainFirst.Unconditional.ContinuationJets.EndpointPaperGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.compact_positive_endpoint_jets_of_nondegenerateEnd, `JainFirst.Unconditional.ContinuationJets.EndpointPaperGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.selected_moving_endpoint_jets_of_escape, `JainFirst.Unconditional.ContinuationJets.EndpointPaperGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.selected_moving_negative_endpoint_jets, `JainFirst.Unconditional.ContinuationJets.EndpointPaperGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.selected_moving_positive_endpoint_jets, `JainFirst.Unconditional.ContinuationJets.EndpointPaperGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.PaperPhysicalJets, `JainFirst.Unconditional.ContinuationJets.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.paperPhysicalJets_of_nonnegative, `JainFirst.Unconditional.ContinuationJets.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.paperPhysicalJets, `JainFirst.Unconditional.ContinuationJets.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.retainedPaperPhysicalJets, `JainFirst.Unconditional.ContinuationJets.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.paper_stage_isClosed, `JainFirst.Unconditional.ContinuationJets.PaperClosedLabels, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.paper_compact_upper_isClosed, `JainFirst.Unconditional.ContinuationJets.PaperClosedLabels, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.compact_chordFinalLower_isClosed, `JainFirst.Unconditional.ContinuationJets.PaperClosedLabels, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.paper_final_lower_isClosed, `JainFirst.Unconditional.ContinuationJets.PaperClosedLabels, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.CompactPhysicalJets, `JainFirst.Unconditional.ContinuationJets.RetainedFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.compactPhysicalJets_of_upgrades, `JainFirst.Unconditional.ContinuationJets.RetainedFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationJets.MovingPhysicalJets, `JainFirst.Unconditional.ContinuationJets.RetainedFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationJets.movingPhysicalJets_of_upgrades, `JainFirst.Unconditional.ContinuationJets.RetainedFamilies, "theorem")]
  unless owners.size == 12 && required.size == 44 do
    throwError "Continuation physical-jets application implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationJets.nativeRecovery,
    `JainFirst.Unconditional.ContinuationJets.PhysicalJetConvergence,
    `JainFirst.Unconditional.ContinuationJets.CentralJetUpgrade,
    `JainFirst.Unconditional.ContinuationJets.NegativeJetUpgrade,
    `JainFirst.Unconditional.ContinuationJets.PositiveJetUpgrade,
    `JainFirst.Unconditional.ContinuationJets.NegativeFamilyPhysicalJets,
    `JainFirst.Unconditional.ContinuationJets.PositiveFamilyPhysicalJets,
    `JainFirst.Unconditional.ContinuationJets.PaperPhysicalJets,
    `JainFirst.Unconditional.ContinuationJets.CompactPhysicalJets,
    `JainFirst.Unconditional.ContinuationJets.MovingPhysicalJets]
  unless contractDefinitions.size == 10 do
    throwError "Continuation physical-jets application contract-definition inventory changed"
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation physical-jets application contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-physical-jets application implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-physical-jets application implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-physical-jets application owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-physical-jets application owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-physical-jets application owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationJets." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-physical-jets application source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-physical-jets application required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-physical-jets application head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-physical-jets application public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-physical-jets application public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-physical-jets application head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-physical-jets application head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-physical-jets application head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-physical-jets application head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-physical-jets application head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-physical-jets application public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_PHYSICAL_JETS_APPLICATION_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation physical-jets application contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation physical-jets application contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation physical-jets application contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_PHYSICAL_JETS_APPLICATION_CONTRACT {contractRow.compress}"
  -- Expose the record fields used by nativeRecovery and the family contracts.
  -- These dependency fields are not added to the application-origin inventory.
  let dependencyContractFields : Array Name := #[
    `JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.smooth,
    `JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.boundary,
    `JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.ends,
    `JainFirst.Unconditional.ContinuationSmoothRecovery.RecoveredMap.limits,
    `JainFirst.Floer.ContinuationStrip.map,
    `JainFirst.Floer.ContinuationStrip.atOutput,
    `JainFirst.Floer.ContinuationStrip.atInput,
    `JainFirst.Floer.ContinuationStrip.atLower,
    `JainFirst.Floer.ContinuationStrip.atUpper,
    `JainFirst.Floer.ContinuationStrip.smooth,
    `JainFirst.Floer.ContinuationStrip.equation,
    `JainFirst.Floer.ContinuationStrip.finiteEnergy]
  for name in dependencyContractFields do
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation physical-jets dependency field: {name}"
    let info := (fullEnv.find? name).get!
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Continuation physical-jets dependency field has an open elaborated type: {name}"
    let renderedType ← liftTermElabM do
      withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr info.type).pretty (width := 1000000)
    if renderedType.contains '⋯' then
      throwError m!"Incomplete continuation physical-jets dependency-field type rendering: {name}"
    let some idx := fullEnv.getModuleIdxFor? name
      | throwError m!"Continuation physical-jets dependency field has no actual owner: {name}"
    let dependencyRow := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson fullEnv.header.moduleNames[idx.toNat]!.toString),
      ("kind", toJson (kindOf info)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("type", toJson renderedType)]
    logInfo m!"CONTINUATION_PHYSICAL_JETS_APPLICATION_DEPENDENCY_FIELD {dependencyRow.compress}"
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
      throwError m!"Continuation-physical-jets application actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-physical-jets application actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-physical-jets application axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_PHYSICAL_JETS_APPLICATION_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_PHYSICAL_JETS_APPLICATION_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("contract_definitions", toJson contractDefinitions.size),
    ("dependency_contract_fields", toJson dependencyContractFields.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_PHYSICAL_JETS_APPLICATION_TOTAL {summary.compress}"
