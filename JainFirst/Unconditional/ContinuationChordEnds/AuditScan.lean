module

public import JainFirst.Unconditional.ContinuationChordEnds.Paper
import all JainFirst.Unconditional.ContinuationChordEnds.Compactify
import all JainFirst.Unconditional.ContinuationChordEnds.Reading
import all JainFirst.Unconditional.ContinuationChordEnds.TailGradient
import all JainFirst.Unconditional.ContinuationChordEnds.Domination
import all JainFirst.Unconditional.ContinuationChordEnds.SliceWidth
import all JainFirst.Unconditional.ContinuationChordEnds.ZeroHEnd
import all JainFirst.Unconditional.ContinuationChordEnds.FinalFrame
import all JainFirst.Unconditional.ContinuationChordEnds.Main
import all JainFirst.Unconditional.ContinuationChordEnds.Families
import all JainFirst.Unconditional.ContinuationChordEnds.Paper
import Lean

/-! # Exhaustive axiom scan of the lane `continuation_chord_ends`

Blueprint action `continuation-maps--central-level-chord-ends`. `Audit` guards every public declaration of
the modules of `JainFirst.Unconditional.ContinuationChordEnds` by name. This file scans EVERY constant registered by those modules, private and
compiler-generated ones included, with `collectAxioms`, and fails if an axiom other than `propext`,
`Classical.choice`, `Quot.sound` occurs or if the number of constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.ContinuationChordEnds.Compactify,
    `JainFirst.Unconditional.ContinuationChordEnds.Reading,
    `JainFirst.Unconditional.ContinuationChordEnds.TailGradient,
    `JainFirst.Unconditional.ContinuationChordEnds.Domination,
    `JainFirst.Unconditional.ContinuationChordEnds.SliceWidth,
    `JainFirst.Unconditional.ContinuationChordEnds.ZeroHEnd,
    `JainFirst.Unconditional.ContinuationChordEnds.FinalFrame,
    `JainFirst.Unconditional.ContinuationChordEnds.Main,
    `JainFirst.Unconditional.ContinuationChordEnds.Families,
    `JainFirst.Unconditional.ContinuationChordEnds.Paper]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 267 do
    throwError m!"unexpected number of constants: {names.size}"
