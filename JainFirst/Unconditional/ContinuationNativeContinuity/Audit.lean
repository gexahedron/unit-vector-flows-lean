module

public import JainFirst.Unconditional.ContinuationNativeContinuity.Core
public import JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces
public import JainFirst.Unconditional.ContinuationNativeContinuity.Families
public import JainFirst.Unconditional.ContinuationNativeContinuity.Paper
public import JainFirst.Unconditional.ContinuationNativeContinuity.EquationAdapter
public import JainFirst.Unconditional.ContinuationNativeContinuity.RetainedAdapter
public import JainFirst.Unconditional.ContinuationNativeContinuity.PaperAdapter
public import JainFirst.Unconditional.ContinuationNativeContinuity.CoherentAdapter
import all JainFirst.Unconditional.ContinuationNativeContinuity.Core
import all JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces
import all JainFirst.Unconditional.ContinuationNativeContinuity.Families
import all JainFirst.Unconditional.ContinuationNativeContinuity.Paper
import all JainFirst.Unconditional.ContinuationNativeContinuity.EquationAdapter
import all JainFirst.Unconditional.ContinuationNativeContinuity.RetainedAdapter
import all JainFirst.Unconditional.ContinuationNativeContinuity.PaperAdapter
import all JainFirst.Unconditional.ContinuationNativeContinuity.CoherentAdapter
import Lean

/-! Exhaustive actual-origin, complete-public-type, contract-definition and
recursive Std3 audit, adapted from the accepted finite-energy audit. Every
implementation origin, including private and
generated declarations, is inspected; all exported theorem and contract
heads must have their exact source-declared kind and original owner. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationNativeContinuity.Core,
    `JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces,
    `JainFirst.Unconditional.ContinuationNativeContinuity.Families,
    `JainFirst.Unconditional.ContinuationNativeContinuity.Paper,
    `JainFirst.Unconditional.ContinuationNativeContinuity.EquationAdapter,
    `JainFirst.Unconditional.ContinuationNativeContinuity.RetainedAdapter,
    `JainFirst.Unconditional.ContinuationNativeContinuity.PaperAdapter,
    `JainFirst.Unconditional.ContinuationNativeContinuity.CoherentAdapter]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationNativeContinuity.continuous_of_local_regional_coordinates, `JainFirst.Unconditional.ContinuationNativeContinuity.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.GaugeRegion, `JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.regionalReadout, `JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.RegionalReadoutContinuous, `JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.GaugeDomain, `JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.carriedState, `JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.SourceCoordinatesContinuous, `JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.continuous_nativeMap_of_sourceCoordinates, `JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.neckInclusion, `JainFirst.Unconditional.ContinuationNativeContinuity.Families, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.continuous_neckInclusion, `JainFirst.Unconditional.ContinuationNativeContinuity.Families, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.TubeRayContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.Families, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.tubeRayContinuity_of_regional, `JainFirst.Unconditional.ContinuationNativeContinuity.Families, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.NegativeRecoveryContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.Families, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.PositiveRecoveryContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.Families, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.CompactRecoveryContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.Families, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.MovingRecoveryContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.Families, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.PaperRecoveryContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.regionalReadoutContinuous_of_background, `JainFirst.Unconditional.ContinuationNativeContinuity.EquationAdapter, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.continuous_nativeMap_of_background, `JainFirst.Unconditional.ContinuationNativeContinuity.EquationAdapter, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.compactRecoveryContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.RetainedAdapter, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.movingRecoveryContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.RetainedAdapter, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.paperRecoveryContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.PaperAdapter, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.continuousRetainedPaperRecoveryContinuity, `JainFirst.Unconditional.ContinuationNativeContinuity.PaperAdapter, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.continuousAt_carriedState_of_phaseNeighbourhood, `JainFirst.Unconditional.ContinuationNativeContinuity.CoherentAdapter, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.correctionAt_mem_original_region, `JainFirst.Unconditional.ContinuationNativeContinuity.CoherentAdapter, "theorem"),
    (`JainFirst.Unconditional.ContinuationNativeContinuity.continuous_nativeMap_of_coherentCorrections, `JainFirst.Unconditional.ContinuationNativeContinuity.CoherentAdapter, "theorem")]
  unless owners.size == 8 && required.size == 26 do
    throwError "Continuation native-continuity implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationNativeContinuity.GaugeRegion,
    `JainFirst.Unconditional.ContinuationNativeContinuity.regionalReadout,
    `JainFirst.Unconditional.ContinuationNativeContinuity.RegionalReadoutContinuous,
    `JainFirst.Unconditional.ContinuationNativeContinuity.GaugeDomain,
    `JainFirst.Unconditional.ContinuationNativeContinuity.carriedState,
    `JainFirst.Unconditional.ContinuationNativeContinuity.SourceCoordinatesContinuous,
    `JainFirst.Unconditional.ContinuationNativeContinuity.neckInclusion,
    `JainFirst.Unconditional.ContinuationNativeContinuity.TubeRayContinuity,
    `JainFirst.Unconditional.ContinuationNativeContinuity.NegativeRecoveryContinuity,
    `JainFirst.Unconditional.ContinuationNativeContinuity.PositiveRecoveryContinuity,
    `JainFirst.Unconditional.ContinuationNativeContinuity.CompactRecoveryContinuity,
    `JainFirst.Unconditional.ContinuationNativeContinuity.MovingRecoveryContinuity,
    `JainFirst.Unconditional.ContinuationNativeContinuity.PaperRecoveryContinuity]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation native-continuity contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-native-continuity implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-native-continuity implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-native-continuity owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-native-continuity owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-native-continuity owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationNativeContinuity." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-native-continuity source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-native-continuity required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-native-continuity head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-native-continuity public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-native-continuity public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-native-continuity head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-native-continuity head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-native-continuity head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-native-continuity head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-native-continuity head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-native-continuity public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_NATIVE_CONTINUITY_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation native-continuity contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation native-continuity contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation native-continuity contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_NATIVE_CONTINUITY_CONTRACT {contractRow.compress}"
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
      throwError m!"Continuation-native-continuity actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-native-continuity actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-native-continuity axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_NATIVE_CONTINUITY_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_NATIVE_CONTINUITY_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_NATIVE_CONTINUITY_TOTAL {summary.compress}"
