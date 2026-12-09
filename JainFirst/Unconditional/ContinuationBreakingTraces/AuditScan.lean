module

public import JainFirst.Unconditional.ContinuationBreakingTraces.Core
public import JainFirst.Unconditional.ContinuationBreakingTraces.Interfaces
public import JainFirst.Unconditional.ContinuationBreakingTraces.Fixed
public import JainFirst.Unconditional.ContinuationBreakingTraces.Compact
public import JainFirst.Unconditional.ContinuationBreakingTraces.Moving
public import JainFirst.Unconditional.ContinuationBreakingTraces.Paper
import all JainFirst.Unconditional.ContinuationBreakingTraces.Core
import all JainFirst.Unconditional.ContinuationBreakingTraces.Interfaces
import all JainFirst.Unconditional.ContinuationBreakingTraces.Fixed
import all JainFirst.Unconditional.ContinuationBreakingTraces.Compact
import all JainFirst.Unconditional.ContinuationBreakingTraces.Moving
import all JainFirst.Unconditional.ContinuationBreakingTraces.Paper
import Lean

/-! # Exhaustive axiom scan of the lane `continuation_breaking_traces`

Blueprint action `continuation-maps--breaking-boundary-traces` (final theorem
`paperBoundaryTraces`, Paper.lean). `Audit` guards every public declaration of the modules
`Core`, `Interfaces`, `Fixed`, `Compact`, `Moving` and `Paper` by name. This file scans EVERY constant registered by those
modules, private and compiler-generated ones included, with `collectAxioms`, and fails if an
axiom other than `propext`, `Classical.choice`, `Quot.sound` occurs or if the number of
constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingTraces.Core,
    `JainFirst.Unconditional.ContinuationBreakingTraces.Interfaces,
    `JainFirst.Unconditional.ContinuationBreakingTraces.Fixed,
    `JainFirst.Unconditional.ContinuationBreakingTraces.Compact,
    `JainFirst.Unconditional.ContinuationBreakingTraces.Moving,
    `JainFirst.Unconditional.ContinuationBreakingTraces.Paper]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 227 do
    throwError m!"unexpected number of constants: {names.size}"
