module

public import JainFirst.Validation.HomotopyCompositionResidual.WindowFourths
public import JainFirst.Validation.HomotopyCompositionResidual.CentralBand
public import JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly
public import JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp
import all JainFirst.Validation.HomotopyCompositionResidual.WindowFourths
import all JainFirst.Validation.HomotopyCompositionResidual.CentralBand
import all JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly
import all JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp
import Lean

/-! Audit the four named original physical composition residual sources.
Check every constant by actual module origin, including private and generated
constants, provide untruncated public types/definition bodies and recursively
reject any axiom outside Std3. This audit alone is not coverage of the
blueprint's original supplier closure or of any restored frame norm. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Validation.HomotopyCompositionResidual.WindowFourths,
    `JainFirst.Validation.HomotopyCompositionResidual.CentralBand,
    `JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly,
    `JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Validation.CompositionWindowFourths.referenceWindow, `JainFirst.Validation.HomotopyCompositionResidual.WindowFourths, "definition"),
    (`JainFirst.Validation.CompositionWindowFourths.shift, `JainFirst.Validation.HomotopyCompositionResidual.WindowFourths, "definition"),
    (`JainFirst.Validation.CompositionWindowFourths.physicalWindow, `JainFirst.Validation.HomotopyCompositionResidual.WindowFourths, "definition"),
    (`JainFirst.Validation.CompositionWindowFourths.weightedFourth, `JainFirst.Validation.HomotopyCompositionResidual.WindowFourths, "definition"),
    (`JainFirst.Validation.CompositionWindowFourths.referenceFourth, `JainFirst.Validation.HomotopyCompositionResidual.WindowFourths, "definition"),
    (`JainFirst.Validation.CompositionWindowFourths.physicalResidual, `JainFirst.Validation.HomotopyCompositionResidual.WindowFourths, "definition"),
    (`JainFirst.Validation.CompositionWindowFourths.physicalDirection, `JainFirst.Validation.HomotopyCompositionResidual.WindowFourths, "definition"),
    (`JainFirst.Validation.CompositionWindowFourths.original_composition_two_windows_weighted_fourths, `JainFirst.Validation.HomotopyCompositionResidual.WindowFourths, "theorem"),
    (`JainFirst.Validation.CompositionCentralResidual.original_composition_central_weighted_physical_residual, `JainFirst.Validation.HomotopyCompositionResidual.CentralBand, "theorem"),
    (`JainFirst.Validation.HomotopyCompositionResidual.original_composition_physical_zero_off_three, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly, "theorem"),
    (`JainFirst.Validation.HomotopyCompositionResidual.weightedPhysical, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly, "definition"),
    (`JainFirst.Validation.HomotopyCompositionResidual.original_composition_three_piece_physical_L4, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly, "theorem"),
    (`JainFirst.Validation.HomotopyCompositionResidual.finite_original_composition_physical_L4, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly, "theorem"),
    (`JainFirst.Validation.HomotopyCompositionResidual.readTangent, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp, "definition"),
    (`JainFirst.Validation.HomotopyCompositionResidual.withinPhysicalResidual, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp, "definition"),
    (`JainFirst.Validation.HomotopyCompositionResidual.continuousOn_withinPhysicalResidual, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp, "theorem"),
    (`JainFirst.Validation.HomotopyCompositionResidual.original_referenceFourth_integrable, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp, "theorem"),
    (`JainFirst.Validation.HomotopyCompositionResidual.original_weightedPhysical_memLp_of_supported_closedStrip, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp, "theorem"),
    (`JainFirst.Validation.HomotopyCompositionResidual.original_composition_weightedPhysical_memLp, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp, "theorem"),
    (`JainFirst.Validation.HomotopyCompositionResidual.original_composition_weightedPhysical_L4, `JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp, "theorem")]
  let guardedHeads : Array Name := #[
    `JainFirst.Validation.CompositionWindowFourths.original_composition_two_windows_weighted_fourths,
    `JainFirst.Validation.CompositionCentralResidual.original_composition_central_weighted_physical_residual,
    `JainFirst.Validation.HomotopyCompositionResidual.original_composition_three_piece_physical_L4,
    `JainFirst.Validation.HomotopyCompositionResidual.finite_original_composition_physical_L4,
    `JainFirst.Validation.HomotopyCompositionResidual.original_composition_weightedPhysical_memLp,
    `JainFirst.Validation.HomotopyCompositionResidual.original_composition_weightedPhysical_L4]
  unless owners.size == 4 && required.size == 20 && guardedHeads.size == 6 do
    throwError "Composition residual source/public-guard inventory changed"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 10 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 10 do
    throwError "Composition residual public-head kernel-kind inventory changed"
  let mut seenGuardedHeads : Array Name := #[]
  for name in guardedHeads do
    if seenGuardedHeads.contains name then
      throwError m!"Duplicate composition residual guarded head: {name}"
    seenGuardedHeads := seenGuardedHeads.push name
    unless required.any (fun row ↦ row.1 == name && row.2.2 == "theorem") do
      throwError m!"Composition residual literal guard does not refer to a required theorem: {name}"
  let instanceProofBodies : Array Name := #[]
  let contractBodies := (required.filter (fun row ↦ row.2.2 == "definition")).map Prod.fst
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
      throwError m!"Duplicate composition residual implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing composition residual implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Composition residual owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Composition residual owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Composition residual owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Validation.HomotopyCompositionResidual." then
      unless owners.contains imp.module do
        throwError m!"Imported composition residual source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate composition residual required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required composition residual head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported composition residual public head: {name}"
    if isPrivateName name then
      throwError m!"Required composition residual public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required composition residual head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required composition residual head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required composition residual head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required composition residual head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required composition residual head has an open elaborated type: {name}"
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
        throwError m!"Incomplete composition residual public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"COMPOSITION_RESIDUAL_PUBLIC {row.compress}"
      if contractBodies.contains name then
        let body ← match info with
          | .defnInfo declaration =>
            if instanceProofBodies.contains name then
              throwError m!"Proper ray named instance proof is not a theorem: {name}"
            pure declaration.value
          | .thmInfo declaration =>
            unless instanceProofBodies.contains name do
              throwError m!"Proper ray theorem body is not an explicitly named instance proof: {name}"
            pure declaration.value
          | _ => throwError m!"Proper ray contract head has no permitted body kind: {name}"
        if body.hasMVar || body.hasFVar || body.hasLooseBVars then
          throwError m!"Proper ray contract head has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr body).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete composition residual contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson (kindOf info)),
          ("body_kind", toJson (if instanceProofBodies.contains name then "instance_proof" else "definition")),
          ("body_fingerprint", toJson ((hash body).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"COMPOSITION_RESIDUAL_CONTRACT {contractRow.compress}"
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
      throwError m!"Composition residual actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Composition residual actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      if guardedHeads.contains name then
        unless axioms.size == allowed.size && allowed.all (fun axiomName ↦ axioms.contains axiomName) do
          throwError m!"Composition residual literal Std3 guard mismatch in {name}"
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive composition residual axiom in {name}: {axiomName}"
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
      logInfo m!"COMPOSITION_RESIDUAL_AXIOMS {row.compress}"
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
    logInfo m!"COMPOSITION_RESIDUAL_ORIGIN {summary.compress}"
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
    ("literal_guard_heads", toJson guardedHeads.size),
    ("expanded_contract_bodies", toJson contractBodies.size),
    ("expanded_definition_bodies", toJson ((contractBodies.filter (fun name ↦ !instanceProofBodies.contains name)).size)),
    ("expanded_instance_proof_bodies", toJson instanceProofBodies.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPOSITION_RESIDUAL_TOTAL {summary.compress}"
