module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase
import JainFirst.Pairwise.MixedStageCobordismRelativeSelectedUniformSignedIndexAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseCoordinates
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseKernel
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase
import Lean

/-! The exact original-tube physical phase, jointly with the actual
carrier-uniform signed Fredholm comparison. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseCoordinates

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseKernel

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelative_phaseOrbit_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelative_phaseOrbit_readout

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualPhase

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativePhaseCoordinates,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseKernel,
    `JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Actual cylindrical phase audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual fixed-boundary phase joint audit passed for {names.size} declarations."
