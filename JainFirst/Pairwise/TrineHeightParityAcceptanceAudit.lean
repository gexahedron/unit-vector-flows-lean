module

public import JainFirst.Pairwise.TrineHeightParityAcceptance
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Pairwise.TrineSpatialHeightPhysicalFrames
import all JainFirst.Pairwise.TrineSpatialHeightAbsoluteParity
import all JainFirst.Pairwise.TrineHeightParityAcceptance
import Lean

/-! Exhaustive kernel dependency check for actual first-height absolute parity. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialHeightCommonWeight,
    `JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex,
    `JainFirst.Pairwise.TrineSpatialHeightPhysicalFrames,
    `JainFirst.Pairwise.TrineSpatialHeightAbsoluteParity,
    `JainFirst.Pairwise.TrineHeightParityAcceptance]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Height-parity module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Height-parity audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"First-height actual absolute parity axiom audit passed for {names.size} declarations."

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_indexParityAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_indexParityAcceptance
