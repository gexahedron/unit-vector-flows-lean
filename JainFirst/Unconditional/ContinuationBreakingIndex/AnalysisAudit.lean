module

public import JainFirst.Unconditional.ContinuationBreakingIndex.Slice
public import JainFirst.Unconditional.ContinuationBreakingIndex.Estimate
public import JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation
import all JainFirst.Unconditional.ContinuationBreakingIndex.Slice
import all JainFirst.Unconditional.ContinuationBreakingIndex.Estimate
import all JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation
import Lean

/-! Exhaustive actual-origin, type/kind and recursive Std3 audit of the
one-phase index argument, quadratic remainder estimate and perturbation
step. Every actual-origin constant, including private and generated ones,
is checked. Every public API head is inventoried explicitly. The kernel
identification definition is also printed with its complete body.

This audit certifies the Lean dependencies of these analytic steps; the
original continuation family and native-chart comparison are assembled
and reviewed separately. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingIndex.Slice,
    `JainFirst.Unconditional.ContinuationBreakingIndex.Estimate,
    `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBreakingIndex.phaseOnKernel_bijective, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.kernelPhaseEquiv, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.kernelPhaseEquiv_apply, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.surjective_finrank_ker_one_of_slice, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_slice, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_sliceIso, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.slice_bijective_of_rightInverse_range, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_rightInverse_range, `JainFirst.Unconditional.ContinuationBreakingIndex.Slice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_derivative_sub_le_of_quadratic_remainder, `JainFirst.Unconditional.ContinuationBreakingIndex.Estimate, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_fderiv_sub_le_of_quadratic_remainder, `JainFirst.Unconditional.ContinuationBreakingIndex.Estimate, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.norm_restriction_sub_le, `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.slice_isInvertible_of_norm_sub, `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_norm_sub, `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingIndex.fredholm_index_one_of_quadratic_remainder, `JainFirst.Unconditional.ContinuationBreakingIndex.Perturbation, "theorem")]
  unless owners.size == 3 && required.size == 14 do
    throwError "Continuation breaking index analysis implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingIndex.kernelPhaseEquiv]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation breaking index kernel definition absent from inventory: {contractName}"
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
      throwError m!"Duplicate continuation-breaking-index-analysis implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-breaking-index-analysis implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-breaking-index-analysis owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-breaking-index-analysis owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-breaking-index-analysis owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationBreakingIndex." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-breaking-index-analysis source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-breaking-index-analysis required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-breaking-index-analysis head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-breaking-index-analysis public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-breaking-index-analysis public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-breaking-index-analysis head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-breaking-index-analysis head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-breaking-index-analysis head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-breaking-index-analysis head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-breaking-index-analysis head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-breaking-index-analysis public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_BREAKING_INDEX_ANALYSIS_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation breaking index analysis contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation breaking index analysis contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation breaking index analysis contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_BREAKING_INDEX_ANALYSIS_CONTRACT {contractRow.compress}"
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
      throwError m!"Continuation-breaking-index-analysis actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-breaking-index-analysis actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-breaking-index-analysis axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_BREAKING_INDEX_ANALYSIS_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_BREAKING_INDEX_ANALYSIS_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_BREAKING_INDEX_ANALYSIS_TOTAL {summary.compress}"
