module

public import JainFirst.Unconditional.BrokenCollarFullConvergence.Consumer
public import JainFirst.Unconditional.BrokenCollarFullConvergence.Generic
public import JainFirst.Unconditional.BrokenCollarFullConvergence.Neck
public import JainFirst.Unconditional.BrokenCollarFullConvergence.Stage
public import JainFirst.Unconditional.BrokenCollarFullConvergence.Trine
import all JainFirst.Unconditional.BrokenCollarFullConvergence.Generic
import all JainFirst.Unconditional.BrokenCollarFullConvergence.Neck
import all JainFirst.Unconditional.BrokenCollarFullConvergence.Stage
import all JainFirst.Unconditional.BrokenCollarFullConvergence.Trine
import all JainFirst.Unconditional.BrokenCollarFullConvergence.Consumer
import Lean

/-! # Exhaustive axiom scan of the lane `broken_collar_full_convergence`

Blueprint action `collar-coverage--broken-collar-full-convergence`. `Audit` guards every public declaration of the
modules of `JainFirst.Unconditional.BrokenCollarFullConvergence` by name. This file scans EVERY constant registered
by those modules, private and compiler-generated ones included, with `collectAxioms`, and fails if an axiom other
than `propext`, `Classical.choice`, `Quot.sound` occurs or if the number of constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[`JainFirst.Unconditional.BrokenCollarFullConvergence.Generic,
    `JainFirst.Unconditional.BrokenCollarFullConvergence.Neck,
    `JainFirst.Unconditional.BrokenCollarFullConvergence.Stage,
    `JainFirst.Unconditional.BrokenCollarFullConvergence.Trine,
    `JainFirst.Unconditional.BrokenCollarFullConvergence.Consumer]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 54 do
    throwError m!"unexpected number of constants: {names.size}"
