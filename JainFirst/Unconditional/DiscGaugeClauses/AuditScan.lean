module

public import JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit
import all JainFirst.Unconditional.DiscGaugeClauses.Interfaces
import all JainFirst.Unconditional.DiscGaugeClauses.Collapse
import all JainFirst.Unconditional.DiscGaugeClauses.Main
import all JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit
import Lean

/-! # Exhaustive axiom scan of the lane `disc_gauge_clauses`

Blueprint action `ordinary-low-dimensional-compactification--disc-gauge-clauses`. `Audit` guards every public
declaration of the modules `Interfaces`, `Collapse`, `Main` and `ConsumerFit` by name. This file scans EVERY
constant registered by those four modules, private and compiler-generated ones included, with
`collectAxioms`, and fails if an axiom other than `propext`, `Classical.choice`, `Quot.sound` occurs or if the
number of constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.DiscGaugeClauses.Interfaces,
    `JainFirst.Unconditional.DiscGaugeClauses.Collapse,
    `JainFirst.Unconditional.DiscGaugeClauses.Main,
    `JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 91 do
    throwError m!"unexpected number of constants: {names.size}"
