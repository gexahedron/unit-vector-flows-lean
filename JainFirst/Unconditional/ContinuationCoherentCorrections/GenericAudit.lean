module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.Newton
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Finite
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Newton
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Finite
import all JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity
import Lean

/-! Exhaustive audit of the main-compatible Newton/finite/continuity core.
This audit does not certify the original all-nine geometric attachment.

Actual-origin, complete-public-type, contract-definition and recursive Std3 audit. Every implementation origin, including private and
generated declarations, is inspected; all exported theorem and contract
heads must have their exact source-declared kind and original owner. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Newton,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite,
    `JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_newton_radius, `JainFirst.Unconditional.ContinuationCoherentCorrections.Newton, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_exponential_neck, `JainFirst.Unconditional.ContinuationCoherentCorrections.Newton, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_uniform_exponential_slice_zeros, `JainFirst.Unconditional.ContinuationCoherentCorrections.Newton, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_positive_common_lower_bound, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.exists_common_upper_bound, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "inductive"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections.mk, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "constructor"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections.later, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "definition"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections.later_correction, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.nonempty_finiteSliceCorrections, `JainFirst.Unconditional.ContinuationCoherentCorrections.Finite, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.phase_surjective_of_ne_zero, `JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuousAt_carried_zero, `JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationCoherentCorrections.continuous_carried_zeros, `JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity, "theorem")]
  unless owners.size == 3 && required.size == 13 do
    throwError "Continuation correction core implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationCoherentCorrections.FiniteSliceCorrections.later]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation correction core contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-correction-core implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-correction-core implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-correction-core owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-correction-core owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-correction-core owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationCoherentCorrections." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-correction-core source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-correction-core required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-correction-core head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-correction-core public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-correction-core public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-correction-core head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-correction-core head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-correction-core head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-correction-core head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-correction-core head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-correction-core public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_CORRECTION_CORE_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation correction core contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation correction core contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation correction core contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_CORRECTION_CORE_CONTRACT {contractRow.compress}"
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
      throwError m!"Continuation-correction-core actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-correction-core actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-correction-core axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_CORRECTION_CORE_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_CORRECTION_CORE_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_CORRECTION_CORE_TOTAL {summary.compress}"
