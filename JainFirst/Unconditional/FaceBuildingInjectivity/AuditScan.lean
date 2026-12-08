module

public import JainFirst.Unconditional.FaceBuildingInjectivity.Main
import all JainFirst.Unconditional.FaceBuildingInjectivity.DiscAut
import all JainFirst.Unconditional.FaceBuildingInjectivity.Components
import all JainFirst.Unconditional.FaceBuildingInjectivity.Faces
import all JainFirst.Unconditional.FaceBuildingInjectivity.UnaryFaces
import all JainFirst.Unconditional.FaceBuildingInjectivity.Main
import Lean

/-! # Exhaustive axiom scan of the lane `face_building_injectivity`

Blueprint action `face-list--face-building-injectivity`. `Audit` guards every public declaration of the
modules of `JainFirst.Unconditional.FaceBuildingInjectivity` by name. This file scans EVERY constant
registered by those modules, private and compiler-generated ones included, with `collectAxioms`, and fails
if an axiom other than `propext`, `Classical.choice`, `Quot.sound` occurs or if the number of constants is
not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.FaceBuildingInjectivity.DiscAut,
    `JainFirst.Unconditional.FaceBuildingInjectivity.Components,
    `JainFirst.Unconditional.FaceBuildingInjectivity.Faces,
    `JainFirst.Unconditional.FaceBuildingInjectivity.UnaryFaces,
    `JainFirst.Unconditional.FaceBuildingInjectivity.Main]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 71 do
    throwError m!"unexpected number of constants: {names.size}"
