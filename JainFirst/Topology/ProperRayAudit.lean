module

public import JainFirst.Topology.ProperRayLastHits
public import JainFirst.Topology.ProperRayArcBarrier
public import JainFirst.Topology.ProperRayFinitePrefixes
public import JainFirst.Topology.ProperRaySlabs
public import JainFirst.Topology.ProperRayClosedPasting
public import JainFirst.Topology.ProperRay
import all JainFirst.Topology.ProperRayLastHits
import all JainFirst.Topology.ProperRayArcBarrier
import all JainFirst.Topology.ProperRayFinitePrefixes
import all JainFirst.Topology.ProperRaySlabs
import all JainFirst.Topology.ProperRayClosedPasting
import all JainFirst.Topology.ProperRay
import Lean

/-! Exhaustive actual-origin audit of the exact proper ray in the original
Hausdorff locally-real target. The six implementation modules are rebuilt as
separate named owners. All originating declarations, including private and
generated constants, are checked recursively. Required public heads and the
exact ray's constructor and field types are printed without omissions.
Original-contract review and fresh executable evidence are separate checks. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Topology.ProperRayLastHits,
    `JainFirst.Topology.ProperRayArcBarrier,
    `JainFirst.Topology.ProperRayFinitePrefixes,
    `JainFirst.Topology.ProperRaySlabs,
    `JainFirst.Topology.ProperRayClosedPasting,
    `JainFirst.Topology.ProperRay]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Topology.ProperRay.HalfRay, `JainFirst.Topology.ProperRayLastHits, "definition"),
    (`JainFirst.Topology.ProperRay.rayZero, `JainFirst.Topology.ProperRayLastHits, "definition"),
    (`JainFirst.Topology.ProperRay.rayStep, `JainFirst.Topology.ProperRayLastHits, "definition"),
    (`JainFirst.Topology.ProperRay.rayZero_val, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.rayStep_val, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.EscapesCompacts, `JainFirst.Topology.ProperRayLastHits, "definition"),
    (`JainFirst.Topology.ProperRay.exists_lastHit, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.lastHit, `JainFirst.Topology.ProperRayLastHits, "definition"),
    (`JainFirst.Topology.ProperRay.lastHit_value, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.le_lastHit_of_eq, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.additiveLastHits, `JainFirst.Topology.ProperRayLastHits, "definition"),
    (`JainFirst.Topology.ProperRay.additiveLastHits_zero_value, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.additiveLastHits_succ_value, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.additiveLastHits_succ_lower, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.le_additiveLastHits_of_eq, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.additiveLastHits_value_ne_succ, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.nat_le_additiveLastHits, `JainFirst.Topology.ProperRayLastHits, "theorem"),
    (`JainFirst.Topology.ProperRay.LocallyReal, `JainFirst.Topology.ProperRayArcBarrier, "definition"),
    (`JainFirst.Topology.ProperRay.exists_realChart, `JainFirst.Topology.ProperRayArcBarrier, "theorem"),
    (`JainFirst.Topology.ProperRay.isOpen_arc_interior, `JainFirst.Topology.ProperRayArcBarrier, "theorem"),
    (`JainFirst.Topology.ProperRay.subset_arc_compl_of_avoids_endpoints, `JainFirst.Topology.ProperRayArcBarrier, "theorem"),
    (`JainFirst.Topology.ProperRay.oldWindow, `JainFirst.Topology.ProperRayFinitePrefixes, "definition"),
    (`JainFirst.Topology.ProperRay.oldTail, `JainFirst.Topology.ProperRayFinitePrefixes, "definition"),
    (`JainFirst.Topology.ProperRay.isPreconnected_oldTail, `JainFirst.Topology.ProperRayFinitePrefixes, "theorem"),
    (`JainFirst.Topology.ProperRay.oldTail_subset_prefix_compl_of_lastHits, `JainFirst.Topology.ProperRayFinitePrefixes, "theorem"),
    (`JainFirst.Topology.ProperRay.exists_additiveLastHit_arcs, `JainFirst.Topology.ProperRayFinitePrefixes, "theorem"),
    (`JainFirst.Topology.ProperRay.exists_injective_additive_prefix, `JainFirst.Topology.ProperRayFinitePrefixes, "theorem"),
    (`JainFirst.Topology.ProperRay.additive_arcs_crossing, `JainFirst.Topology.ProperRayFinitePrefixes, "theorem"),
    (`JainFirst.Topology.ProperRay.rayNat, `JainFirst.Topology.ProperRaySlabs, "definition"),
    (`JainFirst.Topology.ProperRay.rayNat_val, `JainFirst.Topology.ProperRaySlabs, "theorem"),
    (`JainFirst.Topology.ProperRay.newSlab, `JainFirst.Topology.ProperRaySlabs, "definition"),
    (`JainFirst.Topology.ProperRay.isClosed_newSlab, `JainFirst.Topology.ProperRaySlabs, "theorem"),
    (`JainFirst.Topology.ProperRay.isCompact_newSlab, `JainFirst.Topology.ProperRaySlabs, "theorem"),
    (`JainFirst.Topology.ProperRay.mem_newSlab_floor, `JainFirst.Topology.ProperRaySlabs, "theorem"),
    (`JainFirst.Topology.ProperRay.pastedRay, `JainFirst.Topology.ProperRaySlabs, "definition"),
    (`JainFirst.Topology.ProperRay.pastedRay_eq_on_newSlab, `JainFirst.Topology.ProperRaySlabs, "theorem"),
    (`JainFirst.Topology.ProperRay.pastedRay_nat, `JainFirst.Topology.ProperRaySlabs, "theorem"),
    (`JainFirst.Topology.ProperRay.continuous_pastedRay, `JainFirst.Topology.ProperRaySlabs, "theorem"),
    (`JainFirst.Topology.ProperRay.injective_pastedRay, `JainFirst.Topology.ProperRaySlabs, "theorem"),
    (`JainFirst.Topology.ProperRay.image_newSlab_pastedRay, `JainFirst.Topology.ProperRaySlabs, "theorem"),
    (`JainFirst.Topology.ProperRay.exists_compact_mem_nhds_of_locallyReal, `JainFirst.Topology.ProperRayClosedPasting, "theorem"),
    (`JainFirst.Topology.ProperRay.isClosedMap_of_locallyFinite_compact_images, `JainFirst.Topology.ProperRayClosedPasting, "theorem"),
    (`JainFirst.Topology.ProperRay.locallyFinite_newSlab_images_of_escape, `JainFirst.Topology.ProperRayClosedPasting, "theorem"),
    (`JainFirst.Topology.ProperRay.isClosedMap_pastedRay_of_escape, `JainFirst.Topology.ProperRayClosedPasting, "theorem"),
    (`JainFirst.Topology.ProperRay.rayAbove, `JainFirst.Topology.ProperRay, "definition"),
    (`JainFirst.Topology.ProperRay.rayAtLeast, `JainFirst.Topology.ProperRay, "definition"),
    (`JainFirst.Topology.ProperRay.aboveRayInclusion, `JainFirst.Topology.ProperRay, "definition"),
    (`JainFirst.Topology.ProperRay.isOpenEmbedding_aboveRay, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.image_rayAbove_eq_oldTail, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay, `JainFirst.Topology.ProperRay, "inductive"),
    (`JainFirst.Topology.ProperRay.exists_exactProperRay, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.mk, `JainFirst.Topology.ProperRay, "constructor"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.gamma, `JainFirst.Topology.ProperRay, "definition"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.times, `JainFirst.Topology.ProperRay, "definition"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.theta, `JainFirst.Topology.ProperRay, "definition"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.gamma_continuous, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.gamma_injective, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.gamma_proper, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.gamma_positive_open, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.times_step, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.strict_tails, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.reader_value, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.reader_integer, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.reader_slab, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.reader_prefix_bounded, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.reader_tends_to_infinity, `JainFirst.Topology.ProperRay, "theorem"),
    (`JainFirst.Topology.ProperRay.ExactProperRay.reader_sequence_iff, `JainFirst.Topology.ProperRay, "theorem")]
  let guardedHeads : Array Name := #[
    `JainFirst.Topology.ProperRay.exists_lastHit,
    `JainFirst.Topology.ProperRay.le_additiveLastHits_of_eq,
    `JainFirst.Topology.ProperRay.additiveLastHits_succ_lower,
    `JainFirst.Topology.ProperRay.isOpen_arc_interior,
    `JainFirst.Topology.ProperRay.subset_arc_compl_of_avoids_endpoints,
    `JainFirst.Topology.ProperRay.exists_additiveLastHit_arcs,
    `JainFirst.Topology.ProperRay.additive_arcs_crossing,
    `JainFirst.Topology.ProperRay.continuous_pastedRay,
    `JainFirst.Topology.ProperRay.injective_pastedRay,
    `JainFirst.Topology.ProperRay.image_newSlab_pastedRay,
    `JainFirst.Topology.ProperRay.exists_compact_mem_nhds_of_locallyReal,
    `JainFirst.Topology.ProperRay.isClosedMap_pastedRay_of_escape,
    `JainFirst.Topology.ProperRay.image_rayAbove_eq_oldTail,
    `JainFirst.Topology.ProperRay.exists_exactProperRay]
  unless owners.size == 6 && required.size == 67 && guardedHeads.size == 14 do
    throwError "Proper-ray source/public-guard inventory changed"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 47 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 18 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 1 &&
      (required.filter (fun row ↦ row.2.2 == "constructor")).size == 1 do
    throwError "Proper-ray public-head kernel-kind inventory changed"
  let mut seenGuardedHeads : Array Name := #[]
  for name in guardedHeads do
    if seenGuardedHeads.contains name then
      throwError m!"Duplicate proper-ray guarded head: {name}"
    seenGuardedHeads := seenGuardedHeads.push name
    unless required.any (fun row ↦ row.1 == name && row.2.2 == "theorem") do
      throwError m!"Proper-ray literal guard does not refer to a required theorem: {name}"
  let instanceProofBodies : Array Name := #[]
  let contractBodies : Array Name := #[
    `JainFirst.Topology.ProperRay.HalfRay,
    `JainFirst.Topology.ProperRay.rayZero,
    `JainFirst.Topology.ProperRay.rayStep,
    `JainFirst.Topology.ProperRay.EscapesCompacts,
    `JainFirst.Topology.ProperRay.lastHit,
    `JainFirst.Topology.ProperRay.additiveLastHits,
    `JainFirst.Topology.ProperRay.LocallyReal,
    `JainFirst.Topology.ProperRay.oldWindow,
    `JainFirst.Topology.ProperRay.oldTail,
    `JainFirst.Topology.ProperRay.rayNat,
    `JainFirst.Topology.ProperRay.newSlab,
    `JainFirst.Topology.ProperRay.pastedRay,
    `JainFirst.Topology.ProperRay.rayAbove,
    `JainFirst.Topology.ProperRay.rayAtLeast,
    `JainFirst.Topology.ProperRay.aboveRayInclusion,
    `JainFirst.Topology.ProperRay.ExactProperRay.gamma,
    `JainFirst.Topology.ProperRay.ExactProperRay.times,
    `JainFirst.Topology.ProperRay.ExactProperRay.theta]
  unless contractBodies.size == 18 && instanceProofBodies.size == 0 do
    throwError "Proper-ray expanded-contract-body inventory changed"
  let mut seenInstanceProofBodies : Array Name := #[]
  for instanceName in instanceProofBodies do
    if seenInstanceProofBodies.contains instanceName then
      throwError m!"Duplicate proper ray instance proof body: {instanceName}"
    seenInstanceProofBodies := seenInstanceProofBodies.push instanceName
    unless contractBodies.contains instanceName do
      throwError m!"Proper ray instance proof lacks expanded body: {instanceName}"
  let mut seenContractBodies : Array Name := #[]
  for contractName in contractBodies do
    if seenContractBodies.contains contractName then
      throwError m!"Duplicate proper ray contract body: {contractName}"
    seenContractBodies := seenContractBodies.push contractName
    let expectedKind := if instanceProofBodies.contains contractName then "theorem" else "definition"
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == expectedKind) do
      throwError m!"Proper ray contract body is absent from its required kernel-kind inventory: {contractName}"
  for (name, _, kind) in required do
    if kind == "definition" || instanceProofBodies.contains name then
      unless contractBodies.contains name do
        throwError m!"Proper ray required contract head lacks expanded body: {name}"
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
      throwError m!"Duplicate proper-ray implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing proper-ray implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Proper-ray owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Proper-ray owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Proper-ray owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Topology.ProperRay" then
      unless owners.contains imp.module do
        throwError m!"Imported proper-ray source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate proper-ray required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required proper-ray head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported proper-ray public head: {name}"
    if isPrivateName name then
      throwError m!"Required proper-ray public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required proper-ray head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required proper-ray head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required proper-ray head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required proper-ray head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required proper-ray head has an open elaborated type: {name}"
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
        throwError m!"Incomplete proper-ray public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"PROPER_RAY_PUBLIC {row.compress}"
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
          throwError m!"Incomplete proper ray contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson (kindOf info)),
          ("body_kind", toJson (if instanceProofBodies.contains name then "instance_proof" else "definition")),
          ("body_fingerprint", toJson ((hash body).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"PROPER_RAY_CONTRACT {contractRow.compress}"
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
      throwError m!"Proper-ray actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Proper-ray actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      if guardedHeads.contains name then
        unless axioms.size == allowed.size && allowed.all (fun axiomName ↦ axioms.contains axiomName) do
          throwError m!"Proper-ray literal Std3 guard mismatch in {name}"
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive proper-ray axiom in {name}: {axiomName}"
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
      logInfo m!"PROPER_RAY_AXIOMS {row.compress}"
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
    logInfo m!"PROPER_RAY_ORIGIN {summary.compress}"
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
  logInfo m!"PROPER_RAY_TOTAL {summary.compress}"
