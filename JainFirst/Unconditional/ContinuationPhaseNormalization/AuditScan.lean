module

public import JainFirst.Unconditional.ContinuationPhaseNormalization.Core
public import JainFirst.Unconditional.ContinuationPhaseNormalization.SequenceRoots
public import JainFirst.Unconditional.ContinuationPhaseNormalization.PhaseReturn
public import JainFirst.Unconditional.ContinuationPhaseNormalization.Domain
public import JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceDerivative
public import JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceIntegral
public import JainFirst.Unconditional.ContinuationPhaseNormalization.Native
import all JainFirst.Unconditional.ContinuationPhaseNormalization.Core
import all JainFirst.Unconditional.ContinuationPhaseNormalization.SequenceRoots
import all JainFirst.Unconditional.ContinuationPhaseNormalization.PhaseReturn
import all JainFirst.Unconditional.ContinuationPhaseNormalization.Domain
import all JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceDerivative
import all JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceIntegral
import all JainFirst.Unconditional.ContinuationPhaseNormalization.Native
import Lean

/-! Exhaustive actual-origin and recursive standard-axiom audit.
Every implementation declaration is inspected, including private and generated
constants. All source-declared public heads must retain their exact origin and
kind; their complete types and contract-definition bodies are printed. New axioms,
unsafe or partial declarations, and recursive dependencies outside `propext`,
`Classical.choice`, and `Quot.sound` are rejected. The complete transcript is
compiler evidence; original-contract and evidence review remain separate. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationPhaseNormalization.Core,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.SequenceRoots,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.PhaseReturn,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.Domain,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceDerivative,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceIntegral,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.Native]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.physicalTranslate, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "definition"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.physicalTranslate_apply, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.physicalTranslate_zero, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.physicalTranslate_add, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.continuous_physicalTranslate, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.tendsto_physicalTranslate_of_small_shift, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.HasContinuousPhaseReturn, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "definition"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_small_phase_returns, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_negative_normalized_necks_of_small_returns, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_positive_normalized_necks_of_small_returns, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_negative_normalized_necks, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_positive_normalized_necks, `JainFirst.Unconditional.ContinuationPhaseNormalization.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_small_signed_radius, `JainFirst.Unconditional.ContinuationPhaseNormalization.SequenceRoots, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_roots_tendsto_zero_of_local_continuity, `JainFirst.Unconditional.ContinuationPhaseNormalization.SequenceRoots, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_small_returns_of_normalized_phase, `JainFirst.Unconditional.ContinuationPhaseNormalization.PhaseReturn, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.referenceDomain, `JainFirst.Unconditional.ContinuationPhaseNormalization.Domain, "definition"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.referencePhase, `JainFirst.Unconditional.ContinuationPhaseNormalization.Domain, "definition"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.referenceDomain_isOpen, `JainFirst.Unconditional.ContinuationPhaseNormalization.Domain, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.referencePhase_continuousOn, `JainFirst.Unconditional.ContinuationPhaseNormalization.Domain, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.physicalReadback, `JainFirst.Unconditional.ContinuationPhaseNormalization.Domain, "definition"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.physicalProfile_tendsto_of_compact_windows, `JainFirst.Unconditional.ContinuationPhaseNormalization.Domain, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.reference_frame_zero, `JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceDerivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.reference_inverse_fibre_hasMFDerivAt, `JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceDerivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.reference_inverse_shift_hasDerivAt, `JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceDerivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.reference_phase_integrand_hasDerivAt, `JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceDerivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.reference_phase_centre, `JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceIntegral, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.reference_phase_hasDerivAt, `JainFirst.Unconditional.ContinuationPhaseNormalization.ReferenceIntegral, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_reference_small_returns, `JainFirst.Unconditional.ContinuationPhaseNormalization.Native, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_reference_negative_necks, `JainFirst.Unconditional.ContinuationPhaseNormalization.Native, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.exists_reference_positive_necks, `JainFirst.Unconditional.ContinuationPhaseNormalization.Native, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.native_negative_phase_normalization, `JainFirst.Unconditional.ContinuationPhaseNormalization.Native, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhaseNormalization.native_positive_phase_normalization, `JainFirst.Unconditional.ContinuationPhaseNormalization.Native, "theorem")]
  unless owners.size == 7 && required.size == 32 do
    throwError "Continuation phase-normalization implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationPhaseNormalization.physicalTranslate,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.HasContinuousPhaseReturn,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.referenceDomain,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.referencePhase,
    `JainFirst.Unconditional.ContinuationPhaseNormalization.physicalReadback]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation phase normalization contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-phase-normalization implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-phase-normalization implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-sliced-inverse owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-sliced-inverse owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-sliced-inverse owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationPhaseNormalization." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-phase-normalization source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-phase-normalization required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-phase-normalization head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-phase-normalization public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-phase-normalization public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-phase-normalization head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-phase-normalization head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-phase-normalization head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-phase-normalization head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-phase-normalization head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-phase-normalization public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_PHASE_NORMALIZATION_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation phase normalization contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation phase normalization contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation phase normalization contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_PHASE_NORMALIZATION_CONTRACT {contractRow.compress}"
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
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-sliced-inverse actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let info := (fullEnv.find? name).get!
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in continuation-phase-normalization: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial continuation-phase-normalization declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open actual-origin continuation-phase-normalization type: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-phase-normalization axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_PHASE_NORMALIZATION_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_PHASE_NORMALIZATION_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_PHASE_NORMALIZATION_TOTAL {summary.compress}"
