module

public import JainFirst.Pairwise.CompactAutonomousWeightIdentity
import all JainFirst.Pairwise.CompactAutonomousWeightIdentity
import Lean

/-! Exhaustive origin-module and recursive-axiom audit of the compact
autonomous-weight adapter.  Every owned declaration, including generated
declarations, is checked.  The required public theorem types expose the
original endpoints and labelled evaluations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.CompactAutonomousWeightIdentity
  let required : Array (Name × Bool) := #[
    (`JainFirst.Pairwise.CompactAutonomousWeights.evaluated_toContinuation, true),
    (`JainFirst.Pairwise.CompactAutonomousWeights.ordinary_toContinuation, true),
    (`JainFirst.Pairwise.CompactAutonomousWeights.nativeEndContinuationExponent, false),
    (`JainFirst.Pairwise.CompactAutonomousWeights.nativeEndContinuationWeight, false),
    (`JainFirst.Pairwise.CompactAutonomousWeights.nativeEndContinuationExponent_toContinuation, true),
    (`JainFirst.Pairwise.CompactAutonomousWeights.nativeEndContinuationWeight_toContinuation, true),
    (`JainFirst.Pairwise.CompactAutonomousWeights.nativeEndContinuationWeight_quotient, true),
    (`JainFirst.Pairwise.CompactAutonomousWeights.nativeEndContinuationWeight_stationary, true)]
  unless required.size == 8 do
    throwError "Compact autonomous-weight audit must check eight required public heads"
  unless fullEnv.header.moduleNames.contains owner do
    throwError m!"Compact autonomous-weight audit did not import {owner}"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Compact autonomous-weight owner needs direct public and import-all imports"
  let names := fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
  unless names.size ≥ required.size do
    throwError "Compact autonomous-weight audit omitted owned declarations"
  let mut seenRequired : Array Name := #[]
  for (name, isTheorem) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate compact autonomous-weight head: {name}"
    seenRequired := seenRequired.push name
    unless fullEnv.contains name && publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing, private or non-exported compact autonomous-weight head: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Compact autonomous-weight head has no owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Compact autonomous-weight head has wrong owner: {name}"
    match fullEnv.find? name with
    | some (.thmInfo info) =>
      unless isTheorem do
        throwError m!"Compact autonomous-weight definition became a theorem: {name}"
      logInfo m!"Compact autonomous-weight public theorem {name}: {info.type}"
    | some (.defnInfo info) =>
      if isTheorem then
        throwError m!"Compact autonomous-weight theorem became a definition: {name}"
      logInfo m!"Compact autonomous-weight public definition {name}: {info.type}"
    | _ => throwError m!"Unexpected compact autonomous-weight declaration kind: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Compact autonomous-weight audit passed for all {names.size} declarations in its owned module; all {required.size} required public heads have the original owner."
