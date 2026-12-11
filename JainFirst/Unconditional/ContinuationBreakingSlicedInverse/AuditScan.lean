module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Algebra
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.TwoPatch
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Finite
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Algebra
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.TwoPatch
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice
import all JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Finite
import Lean

/-! Exhaustive actual-origin and recursive standard-axiom audit.
Every implementation declaration is inspected, including private and generated
constants. All source-declared public heads must retain their exact origin and
kind; their complete types and contract-definition bodies are printed. New axioms,
unsafe or partial declarations, and recursive dependencies outside `propext`,
`Classical.choice`, and `Quot.sound` are rejected. The complete transcript is
compiler evidence for these conditional theorems, not a native action closure. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Algebra,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.TwoPatch,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice,
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Finite]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_finitePhaseSliceInverse, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Algebra, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_onePhaseSliceInverse, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Algebra, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_cut_injective, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.TwoPatch, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_local_sum, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.TwoPatch, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.kernel_finite_finrank_le_one_of_single_local_direction, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.TwoPatch, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ker_smul_phase, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.isInvertible_prod_of_scaled_phase, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_onePhaseInverse_of_approximate_splice, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_uniform_onePhaseInverse, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice_defect, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_defect_le, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_onePhaseInverse_of_component_cuts, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_common_onePhaseInverse_of_finite, `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Finite, "theorem")]
  unless owners.size == 5 && required.size == 15 do
    throwError "Continuation sliced-inverse implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation sliced inverse contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-sliced-inverse implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-sliced-inverse implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-sliced-inverse owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-sliced-inverse owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-sliced-inverse owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationBreakingSlicedInverse." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-sliced-inverse source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-sliced-inverse required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-sliced-inverse head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-sliced-inverse public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-sliced-inverse public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-sliced-inverse head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-sliced-inverse head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-sliced-inverse head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-sliced-inverse head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-sliced-inverse head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-sliced-inverse public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_SLICED_INVERSE_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation sliced inverse contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation sliced inverse contract definition has an open body: {name}"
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
        logInfo m!"CONTINUATION_SLICED_INVERSE_CONTRACT {contractRow.compress}"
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
    let expectedCounts : Array (Name × Nat) := #[
      (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Algebra, 2),
      (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.TwoPatch, 3),
      (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform, 6),
      (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice, 8),
      (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Finite, 1)]
    let some (_, expectedCount) := expectedCounts.find? (fun row ↦ row.1 == owner)
      | throwError m!"No pinned declaration count for continuation sliced-inverse owner: {owner}"
    unless names.size == expectedCount do
      throwError m!"Unexpected continuation sliced-inverse origin count for {owner}: {names.size}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-sliced-inverse actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let info := (fullEnv.find? name).get!
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in continuation-sliced-inverse: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial continuation-sliced-inverse declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open actual-origin continuation-sliced-inverse type: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-sliced-inverse axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_SLICED_INVERSE_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_SLICED_INVERSE_ORIGIN {summary.compress}"
  unless allNames.size == 20 && (allNames.filter isPrivateName).size == 2 &&
      (allNames.filter publicEnv.contains).size == 18 do
    throwError "Continuation sliced-inverse total/private/exported inventory changed"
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
  logInfo m!"CONTINUATION_SLICED_INVERSE_TOTAL {summary.compress}"
