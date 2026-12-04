module

public import JainFirst.Pairwise.OrdinaryStagePreglueFrame
public import JainFirst.Pairwise.OrdinaryStagePreglueSection
public import JainFirst.Pairwise.OrdinaryStagePreglueBackground
public import JainFirst.Pairwise.OrdinaryStagePreglueRawBackground
public import JainFirst.Pairwise.OrdinaryStagePreglueError
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseError
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
public import JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueFrame
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueRawBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueError
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseError
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import Lean

/-! Exhaustive actual-origin, exported physical-attachment head and recursive
standard-three-axiom audit of the nine restored-preglue implementation
owners. Private and generated declarations are included. Exact source,
compiler, dependency and output hashes are recorded in the strict receipts. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.OrdinaryStagePreglueFrame, #[
      `JainFirst.Pairwise.OrdinaryStagePreglue.centreFrame_norm,
      `JainFirst.Pairwise.OrdinaryStagePreglue.frame_zero,
      `JainFirst.Pairwise.OrdinaryStagePreglue.frame_zero_norm]),
    (`JainFirst.Pairwise.OrdinaryStagePreglueSection, #[
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection,
      `JainFirst.Pairwise.OrdinaryStagePreglue.exists_coefficientSection_of_jetBackground,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.tube,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.background,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.domain,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.domain_open,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.principal_smooth,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.residual_smooth,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.background_mem,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.background_eq,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.compactTube_eq,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.map_zero,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.ends_fixed,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.coefficients,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.boundary_tangent,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.frame_bound,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.equation,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.equation_zero,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.equation_hasFDerivAt_zero,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.centreResidual_eq,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.centreResidual_norm,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.chart,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.equation_ae_residual,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.chart_realized]),
    (`JainFirst.Pairwise.OrdinaryStagePreglueBackground, #[
      `JainFirst.Pairwise.OrdinaryStagePreglue.FullPhysicalPreglue.core,
      `JainFirst.Pairwise.OrdinaryStagePreglue.preglue_straightened_left,
      `JainFirst.Pairwise.OrdinaryStagePreglue.preglue_straightened_right,
      `JainFirst.Pairwise.OrdinaryStagePreglue.exists_preglueCoefficientSection]),
    (`JainFirst.Pairwise.OrdinaryStagePreglueRawBackground, #[
      `JainFirst.Pairwise.OrdinaryStagePreglue.exists_jetBackground_of_raw_tails]),
    (`JainFirst.Pairwise.OrdinaryStagePreglueError, #[
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.continuous_centreResidual,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.exists_offset_of_ae_norm_bound,
      `JainFirst.Pairwise.OrdinaryStagePreglue.CoefficientSection.exists_offset_of_finite_norm_bound,
      `JainFirst.Pairwise.OrdinaryStagePreglue.exists_heightStage_restoredPreglue_error]),
    (`JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes, #[
      `JainFirst.Pairwise.OrdinaryStagePreglue.baseLocalAxes,
      `JainFirst.Pairwise.OrdinaryStagePreglue.baseAxes,
      `JainFirst.Pairwise.OrdinaryStagePreglue.baseAxes_apply,
      `JainFirst.Pairwise.OrdinaryStagePreglue.base_height,
      `JainFirst.Pairwise.OrdinaryStagePreglue.base_chordFlow_block,
      `JainFirst.Pairwise.OrdinaryStagePreglue.base_chordFlow_local]),
    (`JainFirst.Pairwise.OrdinaryStagePreglueBaseError, #[
      `JainFirst.Pairwise.OrdinaryStagePreglue.BasePregluePacket.residual_norm_le_sum,
      `JainFirst.Pairwise.OrdinaryStagePreglue.exists_basePacket_restored_error]),
    (`JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground, #[
      `JainFirst.Pairwise.OrdinaryStagePreglue.exists_basePreglueCoefficientSection]),
    (`JainFirst.Pairwise.OrdinaryStagePreglueEquation, #[
      `JainFirst.Pairwise.OrdinaryStagePreglue.OriginalConstruction,
      `JainFirst.Pairwise.OrdinaryStagePreglue.OriginalConstruction.base,
      `JainFirst.Pairwise.OrdinaryStagePreglue.OriginalConstruction.height,
      `JainFirst.Pairwise.OrdinaryStagePreglue.OriginalConstruction.physical,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.map,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.construction,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.auxiliaryAxes,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.transport,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.coefficientSection,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.offset,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.offset_ae,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.nativeChart,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.nativeChart_center,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.nativeChart_full_ends,
      `JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.nativeChart_realized,
      `JainFirst.Pairwise.OrdinaryStagePreglue.exists_base_restoredPreglue_error,
      `JainFirst.Pairwise.OrdinaryStagePreglue.exists_allStage_restoredPreglue_error])]
  unless owners.size == 9 do
    throwError "Restored preglue error audit must have exactly nine implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate restored preglue error owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing restored preglue error implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Restored preglue error owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Restored preglue error owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty restored preglue error actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate restored preglue error required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported restored preglue error public head: {name}"
      if isPrivateName name then
        throwError m!"Restored preglue error required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Restored preglue error public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive restored preglue error axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ORDINARY_STAGE_PREGLUE_ERROR_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ORDINARY_STAGE_PREGLUE_ERROR_ORIGIN {summary.compress}"
  unless seenRequired.size == 63 do
    throwError "Restored preglue error audit must check exactly 63 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ORDINARY_STAGE_PREGLUE_ERROR_SUMMARY {summary.compress}"
