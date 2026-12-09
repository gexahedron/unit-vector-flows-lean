module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSectionZero
import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedMapRecoveryAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSectionZero
import Lean

/-! Exact actual original zero coverage, jointly with the preceding
same-cylinder phase, finite trace geometry, and weighted map lift. -/

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativePhase_sectionZero_of_actualWeightedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativePhase_sectionZero_of_actualWeightedMap

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseWeightedSectionZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseWeightedSectionZero

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mod := `JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSectionZero
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if env.header.moduleNames[idx.toNat]! == mod then acc.push name else acc
  if names.isEmpty then
    throwError m!"Actual weighted-section zero audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual weighted section zero joint audit passed for {names.size} declarations."
