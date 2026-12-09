module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Window
public import JainFirst.Unconditional.ContinuationPreglueResidual.Frame
public import JainFirst.Unconditional.ContinuationPreglueResidual.Norm
public import JainFirst.Unconditional.ContinuationPreglueResidual.Core
public import JainFirst.Unconditional.ContinuationPreglueResidual.Compact
public import JainFirst.Unconditional.ContinuationPreglueResidual.Moving
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.Paper
public import JainFirst.Unconditional.ContinuationPreglueResidual.Main
public import JainFirst.Unconditional.ContinuationPreglueResidual.Consumer
import all JainFirst.Unconditional.ContinuationPreglueResidual.Window
import all JainFirst.Unconditional.ContinuationPreglueResidual.Frame
import all JainFirst.Unconditional.ContinuationPreglueResidual.Norm
import all JainFirst.Unconditional.ContinuationPreglueResidual.Core
import all JainFirst.Unconditional.ContinuationPreglueResidual.Compact
import all JainFirst.Unconditional.ContinuationPreglueResidual.Moving
import all JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
import all JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
import all JainFirst.Unconditional.ContinuationPreglueResidual.Paper
import all JainFirst.Unconditional.ContinuationPreglueResidual.Main
import all JainFirst.Unconditional.ContinuationPreglueResidual.Consumer
import Lean

/-! Exhaustive actual-origin and recursive Std3 audit.
Every implementation origin, including private and generated declarations,
is inspected. Public heads must be exported by the correct original module.
Compiler/audit success does not replace independent original-contract review. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationPreglueResidual.Window,
    `JainFirst.Unconditional.ContinuationPreglueResidual.Frame,
    `JainFirst.Unconditional.ContinuationPreglueResidual.Norm,
    `JainFirst.Unconditional.ContinuationPreglueResidual.Core,
    `JainFirst.Unconditional.ContinuationPreglueResidual.Compact,
    `JainFirst.Unconditional.ContinuationPreglueResidual.Moving,
    `JainFirst.Unconditional.ContinuationPreglueResidual.EndJets,
    `JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets,
    `JainFirst.Unconditional.ContinuationPreglueResidual.Paper,
    `JainFirst.Unconditional.ContinuationPreglueResidual.Main,
    `JainFirst.Unconditional.ContinuationPreglueResidual.Consumer]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationPreglueResidual.residualWindow, `JainFirst.Unconditional.ContinuationPreglueResidual.Window, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.measurableSet_residualWindow, `JainFirst.Unconditional.ContinuationPreglueResidual.Window, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.measure_residualWindow, `JainFirst.Unconditional.ContinuationPreglueResidual.Window, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.mem_residualWindow_iff, `JainFirst.Unconditional.ContinuationPreglueResidual.Window, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.norm_le_of_residualWindow, `JainFirst.Unconditional.ContinuationPreglueResidual.Window, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.weighted_window_decay, `JainFirst.Unconditional.ContinuationPreglueResidual.Window, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.norm_weighted_residual_le, `JainFirst.Unconditional.ContinuationPreglueResidual.Window, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.residual_rate_pos, `JainFirst.Unconditional.ContinuationPreglueResidual.Window, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.readout_vertical_tube_frame, `JainFirst.Unconditional.ContinuationPreglueResidual.Frame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_uniform_tube_centre_frame_bound, `JainFirst.Unconditional.ContinuationPreglueResidual.Frame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.readout_vertical_centre_frame, `JainFirst.Unconditional.ContinuationPreglueResidual.Norm, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.section_zero_norm_le, `JainFirst.Unconditional.ContinuationPreglueResidual.Norm, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_uniform_centre_frame_bound, `JainFirst.Unconditional.ContinuationPreglueResidual.Norm, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_restoredResidual_bound_of_ambient, `JainFirst.Unconditional.ContinuationPreglueResidual.Norm, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.ambientChordTube, `JainFirst.Unconditional.ContinuationPreglueResidual.Core, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.contDiffOn_ambientChordTube, `JainFirst.Unconditional.ContinuationPreglueResidual.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.ambient_residual_eq_chart_derivatives, `JainFirst.Unconditional.ContinuationPreglueResidual.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_ambient_residual_chart_bound, `JainFirst.Unconditional.ContinuationPreglueResidual.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.cutoffCoordinate, `JainFirst.Unconditional.ContinuationPreglueResidual.Compact, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.eventually_cutoffCoordinate_C1, `JainFirst.Unconditional.ContinuationPreglueResidual.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.coordinate_differentiableAt_of_physical_germ, `JainFirst.Unconditional.ContinuationPreglueResidual.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.negativeCoordinate, `JainFirst.Unconditional.ContinuationPreglueResidual.Compact, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.negative_coordinate_germ, `JainFirst.Unconditional.ContinuationPreglueResidual.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_negative_ambient_residual_exp, `JainFirst.Unconditional.ContinuationPreglueResidual.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.positiveCoordinate, `JainFirst.Unconditional.ContinuationPreglueResidual.Compact, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.positive_coordinate_germ, `JainFirst.Unconditional.ContinuationPreglueResidual.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_positive_ambient_residual_exp, `JainFirst.Unconditional.ContinuationPreglueResidual.Compact, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.negative_retained_residual_exp, `JainFirst.Unconditional.ContinuationPreglueResidual.Moving, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.positive_retained_residual_exp, `JainFirst.Unconditional.ContinuationPreglueResidual.Moving, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.EndpointRateSupplier, `JainFirst.Unconditional.ContinuationPreglueResidual.EndJets, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.endJetsAt_mono_rate, `JainFirst.Unconditional.ContinuationPreglueResidual.EndJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.negative_matchedEndJets, `JainFirst.Unconditional.ContinuationPreglueResidual.EndJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.positive_matchedEndJets, `JainFirst.Unconditional.ContinuationPreglueResidual.EndJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.BreakingRateSuppliers, `JainFirst.Unconditional.ContinuationPreglueResidual.EndJets, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.ambient_relativeFirstJet_of_endJets, `JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.exists_smooth_originalCoordinateReadout, `JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.coordinate_endJets, `JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.ordinary_endpointRateSupplier, `JainFirst.Unconditional.ContinuationPreglueResidual.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.physical_endpointRateSupplier, `JainFirst.Unconditional.ContinuationPreglueResidual.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.final_endpointRateSupplier, `JainFirst.Unconditional.ContinuationPreglueResidual.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.selectedCompact_endpointRateSupplier, `JainFirst.Unconditional.ContinuationPreglueResidual.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.retainedProfile_endpointRateSupplier, `JainFirst.Unconditional.ContinuationPreglueResidual.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.selectedMoving_rateSuppliers, `JainFirst.Unconditional.ContinuationPreglueResidual.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.PaperRateSuppliers, `JainFirst.Unconditional.ContinuationPreglueResidual.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.paperRateSuppliers, `JainFirst.Unconditional.ContinuationPreglueResidual.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.ResidualDecay, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.negative_residual_of_original_weight, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.positive_residual_of_original_weight, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.CompactResidualBounds, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.compactResidualBounds, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.MovingResidualBounds, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.movingResidualBounds, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.PaperResidualBounds, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.paperResidualBounds, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.retainedPaperResidualBounds, `JainFirst.Unconditional.ContinuationPreglueResidual.Main, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.CentreEstimate, `JainFirst.Unconditional.ContinuationPreglueResidual.Consumer, "definition"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.ResidualDecay.centreEstimate, `JainFirst.Unconditional.ContinuationPreglueResidual.Consumer, "theorem"),
    (`JainFirst.Unconditional.ContinuationPreglueResidual.ResidualDecay.mono, `JainFirst.Unconditional.ContinuationPreglueResidual.Consumer, "theorem")]
  unless owners.size == 11 && required.size == 58 do
    throwError "Residual audit implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationPreglueResidual.ResidualDecay,
    `JainFirst.Unconditional.ContinuationPreglueResidual.CompactResidualBounds,
    `JainFirst.Unconditional.ContinuationPreglueResidual.MovingResidualBounds,
    `JainFirst.Unconditional.ContinuationPreglueResidual.PaperResidualBounds,
    `JainFirst.Unconditional.ContinuationPreglueResidual.CentreEstimate]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Residual contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-preglue-residual implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-preglue-residual implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-preglue-residual owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-preglue-residual owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-preglue-residual owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationPreglueResidual." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-preglue-residual source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-preglue-residual required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-preglue-residual head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-preglue-residual public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-preglue-residual public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-preglue-residual head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-preglue-residual head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-preglue-residual head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-preglue-residual head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-preglue-residual head has an open elaborated type: {name}"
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
        throwError m!"Incomplete continuation-preglue-residual public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_PREGLUE_RESIDUAL_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Residual contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Residual contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete residual contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_PREGLUE_RESIDUAL_CONTRACT {contractRow.compress}"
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
      throwError m!"Continuation-preglue-residual actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-preglue-residual actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-preglue-residual axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_PREGLUE_RESIDUAL_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_PREGLUE_RESIDUAL_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_PREGLUE_RESIDUAL_TOTAL {summary.compress}"
