module

public import JainFirst.Unconditional.NativeStripConvergence.Applications
import all JainFirst.Unconditional.NativeStripConvergence.GaugeData
import all JainFirst.Unconditional.NativeStripConvergence.Mobius
import all JainFirst.Unconditional.NativeStripConvergence.Transfer
import all JainFirst.Unconditional.NativeStripConvergence.HalfPlane
import all JainFirst.Unconditional.NativeStripConvergence.Centres
import all JainFirst.Unconditional.NativeStripConvergence.Main
import all JainFirst.Unconditional.NativeStripConvergence.SphereCharts
import all JainFirst.Unconditional.NativeStripConvergence.Applications
import all JainFirst.Unconditional.NativeStripConvergence.ReparamRelation
import all JainFirst.Unconditional.NativeStripConvergence.ReparamConvergence
import all JainFirst.Unconditional.NativeStripConvergence.Reparametrization
import Lean

/-! # Exhaustive axiom scan of the chain-building modules of the lane `native_strip_convergence`

Blueprint action `collar-coverage--native-strip-convergence`. `Audit` guards every public declaration of the
modules `GaugeData`, `Mobius`, `Transfer`, `HalfPlane`, `Centres`, `Main`, `SphereCharts`, `Applications`,
`ReparamRelation`, `ReparamConvergence` and `Reparametrization` by name. This file scans EVERY constant
registered by those eleven modules, private and compiler-generated ones included, with `collectAxioms`, and fails
if an axiom other than `propext`, `Classical.choice`, `Quot.sound` occurs or if the number of constants is not
the recorded one. (The four face modules are scanned in `AuditFace`.) -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.NativeStripConvergence.GaugeData,
    `JainFirst.Unconditional.NativeStripConvergence.Mobius,
    `JainFirst.Unconditional.NativeStripConvergence.Transfer,
    `JainFirst.Unconditional.NativeStripConvergence.HalfPlane,
    `JainFirst.Unconditional.NativeStripConvergence.Centres,
    `JainFirst.Unconditional.NativeStripConvergence.Main,
    `JainFirst.Unconditional.NativeStripConvergence.SphereCharts,
    `JainFirst.Unconditional.NativeStripConvergence.Applications,
    `JainFirst.Unconditional.NativeStripConvergence.ReparamRelation,
    `JainFirst.Unconditional.NativeStripConvergence.ReparamConvergence,
    `JainFirst.Unconditional.NativeStripConvergence.Reparametrization]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 283 do
    throwError m!"unexpected number of constants: {names.size}"
