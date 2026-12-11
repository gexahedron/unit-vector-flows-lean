module

public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Central
public import JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting
public import JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Density
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Native
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Paper
import all JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence
import all JainFirst.Unconditional.ContinuationLimitUniqueness.Central
import all JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting
import all JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison
import all JainFirst.Unconditional.ContinuationLimitUniqueness.Density
import all JainFirst.Unconditional.ContinuationLimitUniqueness.Native
import all JainFirst.Unconditional.ContinuationLimitUniqueness.Paper
import Lean

/-! Exhaustive actual-origin, complete-public-type, contract-definition and
recursive Std3 audit. Every implementation origin, including private and
generated declarations, is inspected; all exported theorem and contract
heads must have their exact source-declared kind and original owner.

The complete types of both structure constructors expose every convergence
field. Projection kinds are compiler-generated and are inspected through the
actual-origin rows, without a guessed kind in the required-head inventory.
All ten definitions have their complete bodies printed. New axioms, unsafe
or partial declarations, and recursive dependencies outside standard three
are rejected, including when a declaration is private or generated. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.Central,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.Density,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.Native,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.Paper]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence, "inductive"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading.mk, `JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence, "constructor"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence, "inductive"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading.mk, `JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence, "constructor"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading.tendsto_at, `JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading.firstJetReading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.central_map_unique, `JainFirst.Unconditional.ContinuationLimitUniqueness.Central, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.central_full_ends_eq, `JainFirst.Unconditional.ContinuationLimitUniqueness.Central, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.continuation_eq_of_map_eq, `JainFirst.Unconditional.ContinuationLimitUniqueness.Central, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.not_interior_and_negative_reading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Central, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.not_interior_and_positive_reading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Central, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.densityReading_of_openStrip, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.integral_closedStrip_eq_openStrip, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.central_and_escaping_energy_le_limit, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.exists_frequently_bounded_end_centres, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.exists_frequently_bounded_native_end_centres, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.not_frequently_bounded_of_opposite_centres, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.map_eq_shift_of_bounded_centres, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.map_eq_shift_of_frequently_bounded_centres, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.full_chords_eq_of_map_eq_shift, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.stripPoint_eq_of_frequently_bounded_centres, `JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.central_densityReading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Density, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.end_densityReading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Density, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.negative_end_densityReading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Density, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.positive_end_densityReading, `JainFirst.Unconditional.ContinuationLimitUniqueness.Density, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.NativeLimit, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeConverges, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveConverges, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.negative_limit_unique, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.positive_limit_unique, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.not_negative_and_positive_limits, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.native_limit_unique, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.native_indexOne_limit_unique, `JainFirst.Unconditional.ContinuationLimitUniqueness.Native, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.negativeBoundaryOfRepresentatives, `JainFirst.Unconditional.ContinuationLimitUniqueness.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.positiveBoundaryOfRepresentatives, `JainFirst.Unconditional.ContinuationLimitUniqueness.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.negativeBoundary_has_representative, `JainFirst.Unconditional.ContinuationLimitUniqueness.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.positiveBoundary_has_representative, `JainFirst.Unconditional.ContinuationLimitUniqueness.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.admissibleFamily_native_limit_unique, `JainFirst.Unconditional.ContinuationLimitUniqueness.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationLimitUniqueness.admissibleFamily_indexOne_limit_unique, `JainFirst.Unconditional.ContinuationLimitUniqueness.Paper, "theorem")]
  unless owners.size == 7 && required.size == 44 do
    throwError "Continuation limit-uniqueness implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.NativeLimit,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeConverges,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveConverges,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.negativeBoundaryOfRepresentatives,
    `JainFirst.Unconditional.ContinuationLimitUniqueness.positiveBoundaryOfRepresentatives]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation limit-uniqueness contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-limit-uniqueness implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-limit-uniqueness implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-limit-uniqueness owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-limit-uniqueness owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-limit-uniqueness owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationLimitUniqueness." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-limit-uniqueness source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-limit-uniqueness required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-limit-uniqueness head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-limit-uniqueness public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-limit-uniqueness public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-limit-uniqueness head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-limit-uniqueness head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-limit-uniqueness head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-limit-uniqueness head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-limit-uniqueness head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-limit-uniqueness public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_LIMIT_UNIQUENESS_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation limit-uniqueness contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation limit-uniqueness contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation finite-energy contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_LIMIT_UNIQUENESS_CONTRACT {contractRow.compress}"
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
    if names.isEmpty then
      throwError m!"Continuation-limit-uniqueness actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-limit-uniqueness actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let info := (fullEnv.find? name).get!
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in continuation-limit-uniqueness: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial continuation-limit-uniqueness declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open actual-origin continuation-limit-uniqueness type: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-limit-uniqueness axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_LIMIT_UNIQUENESS_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_LIMIT_UNIQUENESS_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_LIMIT_UNIQUENESS_TOTAL {summary.compress}"
