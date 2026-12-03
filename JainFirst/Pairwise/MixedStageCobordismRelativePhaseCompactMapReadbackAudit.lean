module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseCompactMapReadback
import JainFirst.Pairwise.MixedStageCobordismRelativePhaseSelectedReturnAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseEmbeddedReadback
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseTargetCoordinates
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseCompactMapReadback
import Lean

/-! The exact compact-open finite coordinate lift jointly with the
original phase return. This audit includes no weighted-state claim. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseCoordinates_injOnTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseCoordinates_injOnTarget

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseTargetCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseTargetCoordinates

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseCompactMapReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseCompactMapReadback

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativePhaseEmbeddedReadback,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseTargetCoordinates,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseCompactMapReadback]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Actual compact map readback audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual compact map readback joint audit passed for {names.size} declarations."
