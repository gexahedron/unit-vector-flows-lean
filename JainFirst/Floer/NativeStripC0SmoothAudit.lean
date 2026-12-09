module

public import JainFirst.Floer.NativeStripC0Smooth
public import JainFirst.Floer.NativeStripC0SmoothStage
public import JainFirst.Floer.NativeStripC0SmoothStageProfiles
import all JainFirst.Floer.NativeStripC0Smooth
import all JainFirst.Floer.NativeStripC0SmoothStage
import all JainFirst.Floer.NativeStripC0SmoothStageProfiles
import Lean

/-! Exhaustive actual-origin and exported-head audit of generic and actual
ordinary-stage physical smooth convergence. Private and generated declarations
are included. Only the standard three recursive axioms are permitted. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.NativeStripC0Smooth, #[
      `JainFirst.Floer.V4.nativeStrip_straightened_convergence_of_locallyUniformly,
      `JainFirst.Floer.V4.nativeStrip_smooth_complex_convergence_of_locallyUniformly,
      `JainFirst.Floer.V4.nativeStrip_smooth_convergence_of_locallyUniformly]),
    (`JainFirst.Floer.NativeStripC0SmoothStage, #[
      `JainFirst.Floer.V4.nativeStageStrip_smooth_complex_convergence_of_locallyUniformly,
      `JainFirst.Floer.V4.nativeStageStrip_smooth_convergence_of_locallyUniformly]),
    (`JainFirst.Floer.NativeStripC0SmoothStageProfiles, #[
      `JainFirst.Floer.V4.nativeStageSelectedProfile_smooth_complex_convergence,
      `JainFirst.Floer.V4.nativeStageSelectedProfile_smooth_convergence])]
  unless owners.size == 3 do
    throwError "Native stage convergence audit must have exactly three implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate native stage convergence owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native stage convergence implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native stage convergence owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native stage convergence owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty native stage convergence actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate native stage convergence required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native stage convergence public head: {name}"
      if isPrivateName name then
        throwError m!"Native stage convergence required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Native stage convergence public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native stage convergence axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_STAGE_SMOOTH_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_STAGE_SMOOTH_ORIGIN {summary.compress}"
  unless seenRequired.size == 7 do
    throwError "Native stage convergence audit must check exactly seven explicit public theorem heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_STAGE_SMOOTH_SUMMARY {summary.compress}"
