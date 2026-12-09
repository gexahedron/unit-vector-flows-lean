module

public import JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy
public import JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueLp
public import JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Compact
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Moving
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Paper
import all JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy
import all JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueLp
import all JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents
import all JainFirst.Unconditional.ContinuationFiniteEnergy.Compact
import all JainFirst.Unconditional.ContinuationFiniteEnergy.Moving
import all JainFirst.Unconditional.ContinuationFiniteEnergy.Paper
import Lean

/-! Exhaustive actual-origin, complete-public-type, contract-definition and
recursive Std3 audit. Every implementation origin, including private and
generated declarations, is inspected; all exported theorem and contract
heads must have their exact source-declared kind and original owner. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy,
    `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueLp,
    `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents,
    `JainFirst.Unconditional.ContinuationFiniteEnergy.Compact,
    `JainFirst.Unconditional.ContinuationFiniteEnergy.Moving,
    `JainFirst.Unconditional.ContinuationFiniteEnergy.Paper]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.framedSection_physicalLongitudinal_memLp_two, `JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.framedSection_finiteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.framedSection_finiteEnergy_of_exactEnds, `JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.memLp_two_of_exterior_agreement, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueLp, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.memLp_two_longitudinal_translate, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueLp, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.memLp_two_longitudinal_of_exterior, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueLp, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.negativePreglue_longitudinal_memLp_two, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueLp, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.positivePreglue_longitudinal_memLp_two, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueLp, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.continuation_fullEndJets_of_original_rates, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.continuation_longitudinal_memLp_two_of_original_rates, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.autonomous_longitudinal_memLp_two_of_original_rate, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.negativePreglue_longitudinal_memLp_two_of_rates, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.positivePreglue_longitudinal_memLp_two_of_rates, `JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueComponents, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.negativeCompact_finiteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.positiveCompact_finiteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.CompactFiniteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Compact, "definition"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.compactFiniteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.negativeMoving_finiteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Moving, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.positiveMoving_finiteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Moving, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.MovingFiniteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Moving, "definition"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.movingFiniteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Moving, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.PaperFiniteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.paperFiniteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationFiniteEnergy.retainedPaperFiniteEnergy, `JainFirst.Unconditional.ContinuationFiniteEnergy.Paper, "theorem")]
  unless owners.size == 6 && required.size == 24 do
    throwError "Continuation finite-energy implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationFiniteEnergy.CompactFiniteEnergy,
    `JainFirst.Unconditional.ContinuationFiniteEnergy.MovingFiniteEnergy,
    `JainFirst.Unconditional.ContinuationFiniteEnergy.PaperFiniteEnergy]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation finite-energy contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-finite-energy implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-finite-energy implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-finite-energy owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-finite-energy owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-finite-energy owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationFiniteEnergy." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-finite-energy source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-finite-energy required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-finite-energy head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-finite-energy public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-finite-energy public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-finite-energy head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-finite-energy head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-finite-energy head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-finite-energy head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-finite-energy head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-finite-energy public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_FINITE_ENERGY_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation finite-energy contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation finite-energy contract definition has an open body: {name}"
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
        logInfo m!"CONTINUATION_FINITE_ENERGY_CONTRACT {contractRow.compress}"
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
      throwError m!"Continuation-finite-energy actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-finite-energy actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-finite-energy axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_FINITE_ENERGY_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_FINITE_ENERGY_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_FINITE_ENERGY_TOTAL {summary.compress}"
