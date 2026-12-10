module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.EnergyExhaustion
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeResidual
public import JainFirst.Unconditional.ContinuationPreglueCloseness.Readings
public import JainFirst.Unconditional.ContinuationPreglueCloseness.TwoLevelControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NormalizedControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues
public import JainFirst.Unconditional.ContinuationPreglueCloseness.Windows
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeConfinement
public import JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.NativeProperty
public import JainFirst.Unconditional.ContinuationPreglueCloseness.Paper
public import JainFirst.Unconditional.ContinuationPreglueCloseness.OriginalConvergence
import all JainFirst.Unconditional.ContinuationPreglueCloseness.EnergyExhaustion
import all JainFirst.Unconditional.ContinuationPreglueCloseness.NativeResidual
import all JainFirst.Unconditional.ContinuationPreglueCloseness.Readings
import all JainFirst.Unconditional.ContinuationPreglueCloseness.TwoLevelControl
import all JainFirst.Unconditional.ContinuationPreglueCloseness.NativeControl
import all JainFirst.Unconditional.ContinuationPreglueCloseness.NormalizedControl
import all JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues
import all JainFirst.Unconditional.ContinuationPreglueCloseness.Windows
import all JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison
import all JainFirst.Unconditional.ContinuationPreglueCloseness.NativeConfinement
import all JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl
import all JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl
import all JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl
import all JainFirst.Unconditional.ContinuationPreglueCloseness.NativeProperty
import all JainFirst.Unconditional.ContinuationPreglueCloseness.Paper
import all JainFirst.Unconditional.ContinuationPreglueCloseness.OriginalConvergence
import Lean

/-! Exhaustive actual-origin, complete-public-type, contract-definition and
recursive Std3 audit. Every implementation origin, including private and
generated declarations, is inspected. All required public heads retain their
complete elaborated types; all eight contract definitions have their full bodies
printed. Independent original-contract and executable-evidence acceptance remain
necessary. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationPreglueCloseness.EnergyExhaustion,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeResidual,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.Readings,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.TwoLevelControl,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeControl,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.NormalizedControl,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.Windows,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeConfinement,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeProperty,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.Paper,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.OriginalConvergence]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.densityExhaustion_residualWindowMass, `JainFirst.Unconditional.ContinuationPreglueCloseness.EnergyExhaustion, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.native_densityExhaustion_residualWindowMass, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeResidual, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.negativeSmoothReading_residualWindowMass, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeResidual, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.positiveSmoothReading_residualWindowMass, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeResidual, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.compactReading_of_centres_sub_tendsto_zero, `JainFirst.Unconditional.ContinuationPreglueCloseness.Readings, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.compactReading_negative_neck, `JainFirst.Unconditional.ContinuationPreglueCloseness.Readings, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.compactReading_positive_neck, `JainFirst.Unconditional.ContinuationPreglueCloseness.Readings, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.negative_neck_error_of_abs_length_error, `JainFirst.Unconditional.ContinuationPreglueCloseness.Readings, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.positive_neck_error_of_abs_length_error, `JainFirst.Unconditional.ContinuationPreglueCloseness.Readings, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.negative_complementary_control, `JainFirst.Unconditional.ContinuationPreglueCloseness.TwoLevelControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.positive_complementary_control, `JainFirst.Unconditional.ContinuationPreglueCloseness.TwoLevelControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.compactReading_tendsto_slice, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.native_twoLevel_near_chord, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.negative_native_complementary_control, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.positive_native_complementary_control, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.negative_complementary_control_at_necks, `JainFirst.Unconditional.ContinuationPreglueCloseness.NormalizedControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.positive_complementary_control_at_necks, `JainFirst.Unconditional.ContinuationPreglueCloseness.NormalizedControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.eventually_flowedSplice_close_chord, `JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.eventually_negativePreglue_splice_values, `JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.eventually_positivePreglue_splice_values, `JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.negativePreglue_global_closeness_of_windows, `JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.positivePreglue_global_closeness_of_windows, `JainFirst.Unconditional.ContinuationPreglueCloseness.PreglueValues, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.twoLevel_comparison, `JainFirst.Unconditional.ContinuationPreglueCloseness.Windows, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.compactReading_uniform_slices, `JainFirst.Unconditional.ContinuationPreglueCloseness.Windows, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.negative_preglue_dist_tendsto_zero, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.positive_preglue_dist_tendsto_zero, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.NativeBreakingConfinement, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeConfinement, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.nativeBreakingConfinement_of_originalEnds, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeConfinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingConfinement, `JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.compactBreakingConfinement, `JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement, `JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.movingBreakingConfinement, `JainFirst.Unconditional.ContinuationPreglueCloseness.MovingControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement, `JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.paperBreakingConfinement, `JainFirst.Unconditional.ContinuationPreglueCloseness.PaperControl, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.NativeBreakingPreglueCloseness, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeProperty, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.nativeBreakingPreglueCloseness_of_confinement, `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeProperty, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingPreglueCloseness, `JainFirst.Unconditional.ContinuationPreglueCloseness.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness, `JainFirst.Unconditional.ContinuationPreglueCloseness.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingPreglueCloseness, `JainFirst.Unconditional.ContinuationPreglueCloseness.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.paperBreakingPreglueCloseness, `JainFirst.Unconditional.ContinuationPreglueCloseness.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.negativeConverges_preglue_closeness, `JainFirst.Unconditional.ContinuationPreglueCloseness.OriginalConvergence, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueCloseness.positiveConverges_preglue_closeness, `JainFirst.Unconditional.ContinuationPreglueCloseness.OriginalConvergence, "theorem")]
  unless owners.size == 16 && required.size == 42 do
    throwError "Continuation preglue-closeness implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeBreakingConfinement,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingConfinement,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingConfinement,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingConfinement,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.NativeBreakingPreglueCloseness,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.CompactBreakingPreglueCloseness,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.MovingBreakingPreglueCloseness,
    `JainFirst.Unconditional.ContinuationPreglueCloseness.PaperBreakingPreglueCloseness]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation preglue-closeness contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-preglue-closeness implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-preglue-closeness implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-preglue-closeness owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-preglue-closeness owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-preglue-closeness owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationPreglueCloseness." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-preglue-closeness source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-preglue-closeness required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-preglue-closeness head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-preglue-closeness public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-preglue-closeness public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-preglue-closeness head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-preglue-closeness head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-preglue-closeness head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-preglue-closeness head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-preglue-closeness head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-preglue-closeness public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_PREGLUE_CLOSENESS_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation preglue-closeness contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation preglue-closeness contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation preglue-closeness contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_PREGLUE_CLOSENESS_CONTRACT {contractRow.compress}"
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
      throwError m!"Continuation-preglue-closeness actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-preglue-closeness actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let info := (fullEnv.find? name).get!
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in continuation-preglue-closeness: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial continuation-preglue-closeness declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open actual-origin continuation-preglue-closeness type: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-preglue-closeness axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_PREGLUE_CLOSENESS_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_PREGLUE_CLOSENESS_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_PREGLUE_CLOSENESS_TOTAL {summary.compress}"
