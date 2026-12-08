module

public import JainFirst.Unconditional.DiscFaceBuildings.ConsumerFit
import all JainFirst.Unconditional.DiscFaceBuildings.DiscStabilizer
import all JainFirst.Unconditional.DiscFaceBuildings.Normalize
import all JainFirst.Unconditional.DiscFaceBuildings.Data
import all JainFirst.Unconditional.DiscFaceBuildings.Independence
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Unconditional.DiscFaceBuildings.Main
import all JainFirst.Unconditional.DiscFaceBuildings.ConsumerFit
import Lean

/-! # Exhaustive axiom scan of the lane `disc_face_buildings`

Blueprint action `ordinary-low-dimensional-compactification--disc-face-buildings`. `Audit` guards every
public declaration of the modules of `JainFirst.Unconditional.DiscFaceBuildings` by name. This file scans
EVERY constant registered by those modules, private and compiler-generated ones included, with
`collectAxioms`, and fails if an axiom other than `propext`, `Classical.choice`, `Quot.sound` occurs or if
the number of constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.DiscFaceBuildings.DiscStabilizer,
    `JainFirst.Unconditional.DiscFaceBuildings.Normalize,
    `JainFirst.Unconditional.DiscFaceBuildings.Data,
    `JainFirst.Unconditional.DiscFaceBuildings.Independence,
    `JainFirst.Unconditional.DiscFaceBuildings.Face,
    `JainFirst.Unconditional.DiscFaceBuildings.Main,
    `JainFirst.Unconditional.DiscFaceBuildings.ConsumerFit]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 197 do
    throwError m!"unexpected number of constants: {names.size}"
