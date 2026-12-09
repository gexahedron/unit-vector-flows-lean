module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseTraceReadback
import JainFirst.Pairwise.MixedStageCobordismRelativePhaseCompactMapReadbackAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseConnectedTrace
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseAmbientDifference
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseTraceReadback
import Lean

/-! True fixed-side trace recovery and same-chord ambient first-jet decay, jointly with the exact native phase and finite inverse. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhase_connectedTraceNeighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhase_connectedTraceNeighborhood

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhase_ambientDifference_firstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhase_ambientDifference_firstJet

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseTargetCoordinates_readTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseTargetCoordinates_readTrace

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativePhaseConnectedTrace,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseAmbientDifference,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseTraceReadback]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Actual fixed-side weighted recovery audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual TraceReadback joint audit passed for {names.size} declarations."
