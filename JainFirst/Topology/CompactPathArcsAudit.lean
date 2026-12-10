module

public import JainFirst.Topology.CompactPathArcsBasic
public import JainFirst.Topology.CompactPathArcsLocal
public import JainFirst.Topology.CompactPathArcs
import all JainFirst.Topology.CompactPathArcsBasic
import all JainFirst.Topology.CompactPathArcsLocal
import all JainFirst.Topology.CompactPathArcs
import Lean

/-! Exhaustive actual-origin audit of endpoint arcs in compact path images.
All declarations in the three implementation modules are recursively audited,
including private and generated declarations. Required public heads retain their
kernel kind, exact origin, and complete exported type. Both definitions used in
the public contracts are printed in full. Mathematical original-contract review
and fresh exact-source compiler evidence remain separate acceptance requirements.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Topology.CompactPathArcsBasic,
    `JainFirst.Topology.CompactPathArcsLocal,
    `JainFirst.Topology.CompactPathArcs]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Topology.CompactPathArcs.affineSubpath, `JainFirst.Topology.CompactPathArcsBasic, "definition"),
    (`JainFirst.Topology.CompactPathArcs.affineSubpath_apply, `JainFirst.Topology.CompactPathArcsBasic, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.affineSubpath_range_subset, `JainFirst.Topology.CompactPathArcsBasic, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.affineSubpath_injective, `JainFirst.Topology.CompactPathArcsBasic, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.trans_injective, `JainFirst.Topology.CompactPathArcsBasic, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.ArcJoinedIn, `JainFirst.Topology.CompactPathArcsBasic, "definition"),
    (`JainFirst.Topology.CompactPathArcs.ArcJoinedIn.refl, `JainFirst.Topology.CompactPathArcsBasic, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.ArcJoinedIn.mono, `JainFirst.Topology.CompactPathArcsBasic, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.ArcJoinedIn.trans, `JainFirst.Topology.CompactPathArcsBasic, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.arcJoinedIn_of_range_subset_chart, `JainFirst.Topology.CompactPathArcsLocal, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.arcJoinedIn_range_of_real_charts, `JainFirst.Topology.CompactPathArcsLocal, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.exists_injective_path_in_range, `JainFirst.Topology.CompactPathArcsLocal, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.exists_injective_path_Icc, `JainFirst.Topology.CompactPathArcs, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.exists_continuous_injective_arc_Icc, `JainFirst.Topology.CompactPathArcs, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.exists_injective_path_of_continuousOn, `JainFirst.Topology.CompactPathArcs, "theorem"),
    (`JainFirst.Topology.CompactPathArcs.exists_continuous_injective_arc_Icc_of_locallyReal, `JainFirst.Topology.CompactPathArcs, "theorem")]
  unless owners.size == 3 && required.size == 16 do
    throwError "Compact path arcs implementation/public-head inventory changed"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 14 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 2 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 0 &&
      (required.filter (fun row ↦ row.2.2 == "constructor")).size == 0 do
    throwError "Compact path arcs public-head kernel-kind inventory changed"
  let instanceProofBodies : Array Name := #[]
  let contractBodies : Array Name := #[
    `JainFirst.Topology.CompactPathArcs.affineSubpath,
    `JainFirst.Topology.CompactPathArcs.ArcJoinedIn]
  unless contractBodies.size == 2 && instanceProofBodies.size == 0 do
    throwError "Compact path arcs expanded-contract-body inventory changed"
  let mut seenInstanceProofBodies : Array Name := #[]
  for instanceName in instanceProofBodies do
    if seenInstanceProofBodies.contains instanceName then
      throwError m!"Duplicate compact path arcs instance proof body: {instanceName}"
    seenInstanceProofBodies := seenInstanceProofBodies.push instanceName
    unless contractBodies.contains instanceName do
      throwError m!"Compact path arcs instance proof lacks expanded body: {instanceName}"
  let mut seenContractBodies : Array Name := #[]
  for contractName in contractBodies do
    if seenContractBodies.contains contractName then
      throwError m!"Duplicate compact path arcs contract body: {contractName}"
    seenContractBodies := seenContractBodies.push contractName
    let expectedKind := if instanceProofBodies.contains contractName then "theorem" else "definition"
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == expectedKind) do
      throwError m!"Compact path arcs contract body is absent from its required kernel-kind inventory: {contractName}"
  for (name, _, kind) in required do
    if kind == "definition" || instanceProofBodies.contains name then
      unless contractBodies.contains name do
        throwError m!"Compact path arcs required contract head lacks expanded body: {name}"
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
      throwError m!"Duplicate compact-path-arcs implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing compact-path-arcs implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Compact-path-arcs owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Compact-path-arcs owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Compact-path-arcs owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Topology.CompactPathArcs" then
      unless owners.contains imp.module do
        throwError m!"Imported compact-path-arcs source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate compact-path-arcs required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required compact-path-arcs head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported compact-path-arcs public head: {name}"
    if isPrivateName name then
      throwError m!"Required compact-path-arcs public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required compact-path-arcs head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required compact-path-arcs head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required compact-path-arcs head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required compact-path-arcs head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required compact-path-arcs head has an open elaborated type: {name}"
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
        throwError m!"Incomplete compact-path-arcs public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"COMPACT_PATH_ARCS_PUBLIC {row.compress}"
      if contractBodies.contains name then
        let body ← match info with
          | .defnInfo declaration =>
            if instanceProofBodies.contains name then
              throwError m!"Compact path arcs named instance proof is not a theorem: {name}"
            pure declaration.value
          | .thmInfo declaration =>
            unless instanceProofBodies.contains name do
              throwError m!"Compact path arcs theorem body is not an explicitly named instance proof: {name}"
            pure declaration.value
          | _ => throwError m!"Compact path arcs contract head has no permitted body kind: {name}"
        if body.hasMVar || body.hasFVar || body.hasLooseBVars then
          throwError m!"Compact path arcs contract head has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr body).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete compact path arcs contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson (kindOf info)),
          ("body_kind", toJson (if instanceProofBodies.contains name then "instance_proof" else "definition")),
          ("body_fingerprint", toJson ((hash body).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"COMPACT_PATH_ARCS_CONTRACT {contractRow.compress}"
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
      throwError m!"Compact-path-arcs actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Compact-path-arcs actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive compact-path-arcs axiom in {name}: {axiomName}"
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
      logInfo m!"COMPACT_PATH_ARCS_AXIOMS {row.compress}"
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
    logInfo m!"COMPACT_PATH_ARCS_ORIGIN {summary.compress}"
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
  logInfo m!"COMPACT_PATH_ARCS_TOTAL {summary.compress}"
