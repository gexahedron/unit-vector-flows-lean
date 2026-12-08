module

public import JainFirst.Unconditional.DiscVertexMapClauses.Concrete
import all JainFirst.Unconditional.DiscVertexMapClauses.Analytic
import all JainFirst.Unconditional.DiscVertexMapClauses.Identify
import all JainFirst.Unconditional.DiscVertexMapClauses.Core
import all JainFirst.Unconditional.DiscVertexMapClauses.Main
import all JainFirst.Unconditional.DiscVertexMapClauses.Concrete
import Lean

/-! # Exhaustive axiom scan of the lane `disc_vertex_map_clauses`

Blueprint action `ordinary-low-dimensional-compactification--disc-vertex-map-clauses`. `Audit` guards every
public declaration of the modules `Analytic`, `Identify`, `Core`, `Main` and `Concrete` by name. This file
scans EVERY constant registered by those five modules, private and compiler-generated ones included, with
`collectAxioms`, and fails if an axiom other than `propext`, `Classical.choice`, `Quot.sound` occurs or if
the number of constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.DiscVertexMapClauses.Analytic,
    `JainFirst.Unconditional.DiscVertexMapClauses.Identify,
    `JainFirst.Unconditional.DiscVertexMapClauses.Core,
    `JainFirst.Unconditional.DiscVertexMapClauses.Main,
    `JainFirst.Unconditional.DiscVertexMapClauses.Concrete]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 66 do
    throwError m!"unexpected number of constants: {names.size}"
