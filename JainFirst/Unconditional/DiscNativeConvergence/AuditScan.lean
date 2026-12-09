module

public import JainFirst.Unconditional.DiscNativeConvergence.Carriers
import all JainFirst.Unconditional.DiscNativeConvergence.MobiusDisc
import all JainFirst.Unconditional.DiscNativeConvergence.Transport
import all JainFirst.Unconditional.DiscNativeConvergence.Coordinates
import all JainFirst.Unconditional.DiscNativeConvergence.Gauges
import all JainFirst.Unconditional.DiscNativeConvergence.Root
import all JainFirst.Unconditional.DiscNativeConvergence.Disc
import all JainFirst.Unconditional.DiscNativeConvergence.Reading
import all JainFirst.Unconditional.DiscNativeConvergence.Main
import all JainFirst.Unconditional.DiscNativeConvergence.Families
import all JainFirst.Unconditional.DiscNativeConvergence.Carriers
import Lean

/-! # Exhaustive axiom scan of the lane `disc_native_convergence`

Blueprint action `collar-coverage--disc-native-convergence`. `Audit` guards every public declaration of the
modules of `JainFirst.Unconditional.DiscNativeConvergence` by name. This file scans EVERY constant registered by
those modules, private and compiler-generated ones included, with `collectAxioms`, and fails if an axiom other
than `propext`, `Classical.choice`, `Quot.sound` occurs or if the number of constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.DiscNativeConvergence.MobiusDisc,
    `JainFirst.Unconditional.DiscNativeConvergence.Transport,
    `JainFirst.Unconditional.DiscNativeConvergence.Coordinates,
    `JainFirst.Unconditional.DiscNativeConvergence.Gauges,
    `JainFirst.Unconditional.DiscNativeConvergence.Root,
    `JainFirst.Unconditional.DiscNativeConvergence.Disc,
    `JainFirst.Unconditional.DiscNativeConvergence.Reading,
    `JainFirst.Unconditional.DiscNativeConvergence.Main,
    `JainFirst.Unconditional.DiscNativeConvergence.Families,
    `JainFirst.Unconditional.DiscNativeConvergence.Carriers]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 258 do
    throwError m!"unexpected number of constants: {names.size}"
