module

public import JainFirst.Pairwise.TrineSpatialRoundFrameBoundaryPhase
import all JainFirst.Pairwise.TrineSpatialRoundFrameBoundaryPhase
import Lean

/-! Exhaustive audit of the actual horizontal section-ray and transported
boundary-plane comparison, including the compactified endpoints. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.roundSectionBoundaryPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.roundSectionBoundaryPhase

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.roundSectionHorizontalAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineSpatialHeightModelReadout.roundSectionHorizontalAngle

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[ `JainFirst.Pairwise.TrineSpatialRoundFrameBoundaryPhase ]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Audit did not import {moduleName}"
    let names := env.constants.fold (init := #[]) fun acc name _ ↦
      match env.getModuleIdxFor? name with
      | none => acc
      | some idx => if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
    if names.isEmpty then
      throwError m!"Audit found no declarations in {moduleName}"
    for name in names do
      for axiomName in (← collectAxioms name) do
        unless allowed.contains axiomName do
          throwError m!"Unexpected axiom in {name}: {axiomName}"
    total := total + names.size
    logInfo m!"Actual round boundary-phase audit: {moduleName}: {names.size} declarations."
  logInfo m!"Actual round boundary-phase audit passed for {total} declarations in {modules.size} modules."
