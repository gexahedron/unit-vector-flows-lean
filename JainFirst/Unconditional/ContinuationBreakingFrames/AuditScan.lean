module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube
public import JainFirst.Unconditional.ContinuationBreakingFrames.Offset
public import JainFirst.Unconditional.ContinuationBreakingFrames.RotationFrame
public import JainFirst.Unconditional.ContinuationBreakingFrames.Neck
public import JainFirst.Unconditional.ContinuationBreakingFrames.NeckJet
public import JainFirst.Unconditional.ContinuationBreakingFrames.SpliceFrames
public import JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.ContinuationBreakingFrames.FlowRotation
public import JainFirst.Unconditional.ContinuationBreakingFrames.EndJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.Branes
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassEnds
public import JainFirst.Unconditional.ContinuationBreakingFrames.PaperCompact
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFlow
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingFrame
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSections
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
public import JainFirst.Unconditional.ContinuationBreakingFrames.Admissible
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper
import all JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
import all JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube
import all JainFirst.Unconditional.ContinuationBreakingFrames.Offset
import all JainFirst.Unconditional.ContinuationBreakingFrames.RotationFrame
import all JainFirst.Unconditional.ContinuationBreakingFrames.Neck
import all JainFirst.Unconditional.ContinuationBreakingFrames.NeckJet
import all JainFirst.Unconditional.ContinuationBreakingFrames.SpliceFrames
import all JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice
import all JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
import all JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
import all JainFirst.Unconditional.ContinuationBreakingFrames.FlowRotation
import all JainFirst.Unconditional.ContinuationBreakingFrames.EndJets
import all JainFirst.Unconditional.ContinuationBreakingFrames.Branes
import all JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric
import all JainFirst.Unconditional.ContinuationBreakingFrames.ClassEnds
import all JainFirst.Unconditional.ContinuationBreakingFrames.PaperCompact
import all JainFirst.Unconditional.ContinuationBreakingFrames.MovingFlow
import all JainFirst.Unconditional.ContinuationBreakingFrames.MovingFrame
import all JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice
import all JainFirst.Unconditional.ContinuationBreakingFrames.MovingSections
import all JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
import all JainFirst.Unconditional.ContinuationBreakingFrames.Admissible
import all JainFirst.Unconditional.ContinuationBreakingFrames.MovingJets
import all JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
import all JainFirst.Unconditional.ContinuationBreakingFrames.Paper
import Lean

/-! # Exhaustive axiom scan of the lane `continuation_breaking_frames`

Blueprint action `continuation-maps--breaking-uniform-frames` (final theorem
`paperBreakingFrames`, Paper.lean). `Audit` guards every public declaration of the modules
`Interfaces`, `Restored`, `UniformTube`, `Offset`, `RotationFrame`, `Neck`, `NeckJet`, `SpliceFrames`, `BreakingSplice`, `UniformSections`, `Assembly`, `FlowRotation`, `EndJets`, `Branes`, `ClassGeneric`, `ClassEnds`, `PaperCompact`, `MovingFlow`, `MovingFrame`, `MovingSplice`, `MovingSections`, `MovingAssembly`, `Admissible`, `MovingJets`, `MovingPaper` and `Paper` by name. This file scans EVERY constant registered by those
modules, private and compiler-generated ones included, with `collectAxioms`, and fails if an
axiom other than `propext`, `Classical.choice`, `Quot.sound` occurs or if the number of
constants is not the recorded one. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mods : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces,
    `JainFirst.Unconditional.ContinuationBreakingFrames.Restored,
    `JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube,
    `JainFirst.Unconditional.ContinuationBreakingFrames.Offset,
    `JainFirst.Unconditional.ContinuationBreakingFrames.RotationFrame,
    `JainFirst.Unconditional.ContinuationBreakingFrames.Neck,
    `JainFirst.Unconditional.ContinuationBreakingFrames.NeckJet,
    `JainFirst.Unconditional.ContinuationBreakingFrames.SpliceFrames,
    `JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice,
    `JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections,
    `JainFirst.Unconditional.ContinuationBreakingFrames.Assembly,
    `JainFirst.Unconditional.ContinuationBreakingFrames.FlowRotation,
    `JainFirst.Unconditional.ContinuationBreakingFrames.EndJets,
    `JainFirst.Unconditional.ContinuationBreakingFrames.Branes,
    `JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric,
    `JainFirst.Unconditional.ContinuationBreakingFrames.ClassEnds,
    `JainFirst.Unconditional.ContinuationBreakingFrames.PaperCompact,
    `JainFirst.Unconditional.ContinuationBreakingFrames.MovingFlow,
    `JainFirst.Unconditional.ContinuationBreakingFrames.MovingFrame,
    `JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice,
    `JainFirst.Unconditional.ContinuationBreakingFrames.MovingSections,
    `JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly,
    `JainFirst.Unconditional.ContinuationBreakingFrames.Admissible,
    `JainFirst.Unconditional.ContinuationBreakingFrames.MovingJets,
    `JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper,
    `JainFirst.Unconditional.ContinuationBreakingFrames.Paper]
  let mut names : Array Name := #[]
  for m in mods do
    match fullEnv.getModuleIdx? m with
    | some i => names := names ++ (fullEnv.header.moduleData[i.toNat]!).constNames
    | none => throwError m!"module not imported: {m}"
  for name in names do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError m!"non-standard axiom {ax} in {name}"
  unless names.size = 1965 do
    throwError m!"unexpected number of constants: {names.size}"
