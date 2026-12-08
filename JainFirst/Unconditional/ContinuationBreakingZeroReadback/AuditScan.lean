module

public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic
public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Retained
public import JainFirst.Unconditional.ContinuationBreakingZeroReadback.Paper
import all JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic
import all JainFirst.Unconditional.ContinuationBreakingZeroReadback.Retained
import all JainFirst.Unconditional.ContinuationBreakingZeroReadback.Paper
import Lean

/-! # Exhaustive axiom scan of the lane `continuation_breaking_zero_readback`

Blueprint action `continuation-maps--breaking-native-zero-readback`. `Audit` guards every public declaration of the
modules `Generic`, `Retained` and `Paper` by name. This file scans EVERY constant registered by those modules,
private and compiler-generated ones included, with `collectAxioms`, and fails if an axiom
other than `propext`, `Classical.choice`, `Quot.sound` occurs or if the number of constants
is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingZeroReadback.Generic,
    `JainFirst.Unconditional.ContinuationBreakingZeroReadback.Retained,
    `JainFirst.Unconditional.ContinuationBreakingZeroReadback.Paper]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 72 do
    throwError m!"unexpected number of constants: {names.size}"
