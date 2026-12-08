module

public import JainFirst.Unconditional.ContinuationChordMatching.Producers
import all JainFirst.Unconditional.ContinuationChordMatching.Generic
import all JainFirst.Unconditional.ContinuationChordMatching.Matching
import all JainFirst.Unconditional.ContinuationChordMatching.Neck
import all JainFirst.Unconditional.ContinuationChordMatching.Complete
import all JainFirst.Unconditional.ContinuationChordMatching.Chain
import all JainFirst.Unconditional.ContinuationChordMatching.Uniqueness
import all JainFirst.Unconditional.ContinuationChordMatching.Energy
import all JainFirst.Unconditional.ContinuationChordMatching.Compact
import all JainFirst.Unconditional.ContinuationChordMatching.Cylindrical
import all JainFirst.Unconditional.ContinuationChordMatching.Paper
import all JainFirst.Unconditional.ContinuationChordMatching.Producers
import Lean

/-! # Exhaustive axiom scan of the lane `continuation_chord_matching`

Blueprint action `continuation-maps--level-chord-matching`. `Audit` guards every public declaration of the
modules of `JainFirst.Unconditional.ContinuationChordMatching` by name. This file scans EVERY constant registered
by those modules, private and compiler-generated ones included, with `collectAxioms`, and fails if an axiom other
than `propext`, `Classical.choice`, `Quot.sound` occurs or if the number of constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.ContinuationChordMatching.Generic,
    `JainFirst.Unconditional.ContinuationChordMatching.Matching,
    `JainFirst.Unconditional.ContinuationChordMatching.Neck,
    `JainFirst.Unconditional.ContinuationChordMatching.Complete,
    `JainFirst.Unconditional.ContinuationChordMatching.Chain,
    `JainFirst.Unconditional.ContinuationChordMatching.Uniqueness,
    `JainFirst.Unconditional.ContinuationChordMatching.Energy,
    `JainFirst.Unconditional.ContinuationChordMatching.Compact,
    `JainFirst.Unconditional.ContinuationChordMatching.Cylindrical,
    `JainFirst.Unconditional.ContinuationChordMatching.Paper,
    `JainFirst.Unconditional.ContinuationChordMatching.Producers]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 318 do
    throwError m!"unexpected number of constants: {names.size}"
