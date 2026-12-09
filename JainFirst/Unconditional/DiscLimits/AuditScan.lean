module

public import JainFirst.Unconditional.DiscLimits.Identification
import all JainFirst.Unconditional.DiscLimits.RootedLimits
import all JainFirst.Unconditional.DiscLimits.Identification
import Lean

/-! # Exhaustive axiom scan of the lane `disc_limits`

`RootedLimits` is the regression module of the re-rooting repair (not a blueprint action);
`Identification` is a COMPONENT of the blueprint action `face-list--disc-limits` (not the action).
`Audit` guards every public declaration of `JainFirst.Unconditional.DiscLimits` by name. This file scans
EVERY constant registered by those modules, private and compiler-generated ones included, with
`collectAxioms`, and fails if an axiom other than `propext`, `Classical.choice`, `Quot.sound` occurs or if
the number of constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.DiscLimits.RootedLimits,
    `JainFirst.Unconditional.DiscLimits.Identification]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 60 do
    throwError m!"unexpected number of constants: {names.size}"
