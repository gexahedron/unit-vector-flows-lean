module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Paper
import all JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates
import all JainFirst.Unconditional.ContinuationBreakingPreglue.Splice
import all JainFirst.Unconditional.ContinuationBreakingPreglue.Main
import all JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
import all JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesCompact
import all JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesMoving
import all JainFirst.Unconditional.ContinuationBreakingPreglue.Paper
import Lean

/-! # Exhaustive axiom scan of the lane `continuation_breaking_preglue`

Blueprint action `continuation-maps--breaking-preglue`. `Audit` guards every public declaration of the
modules `Coordinates`, `Splice`, `Main`, `EndCoordinates`, `ClassesCompact`, `ClassesMoving` and `Paper` by
name. This file scans EVERY constant registered by those seven modules, private and compiler-generated ones
included, with `collectAxioms`, and fails if an axiom other than `propext`, `Classical.choice`,
`Quot.sound` occurs or if the number of constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates,
    `JainFirst.Unconditional.ContinuationBreakingPreglue.Splice,
    `JainFirst.Unconditional.ContinuationBreakingPreglue.Main,
    `JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates,
    `JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesCompact,
    `JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesMoving,
    `JainFirst.Unconditional.ContinuationBreakingPreglue.Paper]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 397 do
    throwError m!"unexpected number of constants: {names.size}"
