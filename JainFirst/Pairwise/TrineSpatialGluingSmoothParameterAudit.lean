module

public import JainFirst.Pairwise.TrineHeightGluingSmoothOffset
import all JainFirst.Pairwise.TrineSpatialGluingSmoothParameterCompact
import all JainFirst.Pairwise.TrineSpatialGluingSmoothParameterBackground
import all JainFirst.Pairwise.TrineSpatialGluingSmoothParameterReadout
import all JainFirst.Pairwise.TrineHeightGluingSmoothParameterBackground
import all JainFirst.Pairwise.TrineHeightGluingSmoothParameterReadout
import all JainFirst.Pairwise.TrineHeightGluingSmoothOffset
import Lean

/-! Exhaustive origin audit for smooth actual compact-neck backgrounds,
original coefficient restrictions and weighted target offsets, including private and
generated declarations. Only the standard foundational axioms are allowed. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialGluingSmoothParameterCompact,
    `JainFirst.Pairwise.TrineSpatialGluingSmoothParameterBackground,
    `JainFirst.Pairwise.TrineSpatialGluingSmoothParameterReadout,
    `JainFirst.Pairwise.TrineHeightGluingSmoothParameterBackground,
    `JainFirst.Pairwise.TrineHeightGluingSmoothParameterReadout,
    `JainFirst.Pairwise.TrineHeightGluingSmoothOffset]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Gluing parameter audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless names.any (fun name ↦
        env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]! == moduleName) do
      throwError m!"Gluing parameter audit found no declarations in {moduleName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let moduleName := env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]!
    let row := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("name", toJson name.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_GLUING_SMOOTH_PARAMETER53_AXIOMS {row.compress}"
  logInfo m!"Smooth gluing parameter audit passed for {names.size} declarations in {modules.size} modules."
