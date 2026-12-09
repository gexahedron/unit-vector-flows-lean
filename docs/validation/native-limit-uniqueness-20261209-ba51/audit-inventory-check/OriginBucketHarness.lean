module

import Lean
import all Init.Prelude
import all Lean.Environment
import all Lean.Data.Json.Basic
import all Std.Data.HashMap.Basic

open Lean Elab Command

private theorem currentModulePrivateWitness : True := True.intro

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let owners : Array Name := #[`Init.Prelude, `Lean.Environment,
    `Lean.Data.Json.Basic, `Std.Data.HashMap.Basic]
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
  let mut total := 0
  let mut privateCount := 0
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Harness did not import actual origin {owner}"
    let original := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if original.isEmpty then
      throwError m!"Harness real origin unexpectedly empty: {owner}"
    unless names == original do
      throwError m!"Single-pass inventory differs from original scan for {owner}"
    let count := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + count
    let row := Json.mkObj [("module", toJson owner.toString),
      ("declarations", toJson names.size), ("private", toJson count)]
    logInfo m!"ORIGIN_BUCKET_MATCH {row.compress}"
  unless privateCount > 0 do
    throwError "Harness did not exercise actual imported private declarations"
  unless (namesByOrigin.getD `IntentionallyMissingOrigin #[]).isEmpty do
    throwError "Unexpected inventory for an absent origin"
  let summary := Json.mkObj [("origins", toJson owners.size),
    ("declarations", toJson total), ("private", toJson privateCount),
    ("identical_to_original_scan", toJson true)]
  logInfo m!"ORIGIN_BUCKET_SUMMARY {summary.compress}"
