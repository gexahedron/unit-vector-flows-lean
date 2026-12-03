module

public import JainFirst.Pairwise.TrineHeightChainEnergy
import all JainFirst.Pairwise.TrineHeightChainEnergy
public import JainFirst.Pairwise.TrineHeightChainLength
import all JainFirst.Pairwise.TrineHeightChainLength
public import JainFirst.Pairwise.TrineHeightSelectedChainLength
import all JainFirst.Pairwise.TrineHeightSelectedChainLength
public import JainFirst.Pairwise.TrineSpatialChordDeterminantSection
import all JainFirst.Pairwise.TrineSpatialChordDeterminantSection
import Lean

/-! Exhaustive audit of actual strip-chain energy, length, selected profiles, and fixed chord determinant sections. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`JainFirst.Pairwise.TrineHeightChainEnergy, `JainFirst.Pairwise.TrineHeightChainLength, `JainFirst.Pairwise.TrineHeightSelectedChainLength, `JainFirst.Pairwise.TrineSpatialChordDeterminantSection]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Audit did not import {moduleName}"
    let names := env.constants.fold (init := #[]) fun acc name _ ↦
      match env.getModuleIdxFor? name with
      | none => acc
      | some idx => if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
    if names.isEmpty then
      throwError m!"Audit found no declarations in {moduleName}"
    for name in names do
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError m!"Unexpected axiom in {name}: {axiomName}"
    total := total + names.size
    logInfo m!"Actual strip-chain geometry audit: {moduleName}: {names.size} declarations."
  logInfo m!"Actual strip-chain geometry audit passed for {total} declarations in {modules.size} modules."
