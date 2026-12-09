module

public import JainFirst.Pairwise.NativeHeightOneDiagonal
import all JainFirst.Pairwise.NativeHeightOneDiagonal
import Lean

/-! Exhaustive origin-module and recursive-axiom audit of the actual
native one-diagonal adapter, including its private algebraic helper and
generated declarations. The geometric one-diagonal identity remains a
public theorem input. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeHeightOneDiagonal
  let required : Array Name := #[
    `JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeightReversal_cross_fibre_scalar,
    `JainFirst.Pairwise.NativeTorusWeights.nativeHeightReversal_cross_fibre_finite_count,
    `JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_cross_fibre_reversal,
    `JainFirst.Pairwise.NativeTorusWeights.nativeHeightFiniteMatrix_eq_zero_of_one_diagonal,
    `JainFirst.Pairwise.NativeTorusWeights.nativeHeightFinite_count_eq_zero_of_one_diagonal]
  unless required.size == 5 do
    throwError "Native one-diagonal audit must check five required public theorems"
  unless fullEnv.header.moduleNames.contains owner do
    throwError m!"Native one-diagonal audit did not import {owner}"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Native one-diagonal owner needs direct public and import-all imports"
  let names := fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
  unless names.size > required.size do
    throwError "Native one-diagonal audit omitted the private algebraic helper"
  let mut seenRequired : Array Name := #[]
  for name in required do
    if seenRequired.contains name then
      throwError m!"Duplicate required native one-diagonal head: {name}"
    seenRequired := seenRequired.push name
    unless fullEnv.contains name && publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing, private or non-exported native one-diagonal head: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Native one-diagonal head has no owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Native one-diagonal head has wrong owner: {name}"
    match fullEnv.find? name with
    | some (.thmInfo info) => logInfo m!"Native one-diagonal public theorem {name}: {info.type}"
    | _ => throwError m!"Native one-diagonal head is not a theorem: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Native one-diagonal audit passed for all {names.size} declarations in its owned module; all {required.size} required public theorems have the original owner."
