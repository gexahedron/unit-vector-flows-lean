module

public import JainFirst.Unconditional.BrokenEndAcceptance.Core
public import JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar
public import JainFirst.Unconditional.BrokenEndAcceptance.Stage
public import JainFirst.Unconditional.BrokenEndAcceptance.Trine
public import JainFirst.Unconditional.BrokenEndAcceptance.Consumer
public import JainFirst.Unconditional.BrokenEndAcceptance.Selected
import all JainFirst.Unconditional.BrokenEndAcceptance.Core
import all JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar
import all JainFirst.Unconditional.BrokenEndAcceptance.Stage
import all JainFirst.Unconditional.BrokenEndAcceptance.Trine
import all JainFirst.Unconditional.BrokenEndAcceptance.Consumer
import all JainFirst.Unconditional.BrokenEndAcceptance.Selected
import Lean

/-! # Exhaustive axiom scan of the lane `broken_end_acceptance`

Blueprint action `strip-gluing--broken-end-acceptance`. `Audit` guards every public declaration of the
modules of `JainFirst.Unconditional.BrokenEndAcceptance` by name. This file scans EVERY constant registered
by those modules, private and compiler-generated ones included, with `collectAxioms`, and fails if an axiom
other than `propext`, `Classical.choice`, `Quot.sound` occurs or if the number of constants is not the
recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[`JainFirst.Unconditional.BrokenEndAcceptance.Core,
    `JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar,
    `JainFirst.Unconditional.BrokenEndAcceptance.Stage,
    `JainFirst.Unconditional.BrokenEndAcceptance.Trine,
    `JainFirst.Unconditional.BrokenEndAcceptance.Consumer,
    `JainFirst.Unconditional.BrokenEndAcceptance.Selected]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 174 do
    throwError m!"unexpected number of constants: {names.size}"
