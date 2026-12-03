module

public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex
import JainFirst.Pairwise.MixedStageCobordismRelativeSelectedNativeIndexAudit
import JainFirst.Pairwise.CobordismFixedBoundaryUniformWeightSliceAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativeUniformZeroIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections
import all JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex
import Lean

/-! The literal signed comparison is verified jointly with the published
no-shrink uniform analytic section and the actual selected supports. -/

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeActualZeroWeightIndex_eq_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeActualZeroWeightIndex_eq_round

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeActualZeroWeightDifference_eq_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeActualZeroWeightDifference_eq_disc

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeUniformLabelSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeUniformLabelSections

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeUniformPairReadout_of_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeUniformPairReadout_of_reference

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativeUniformZeroIndex,
    `JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections,
    `JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Uniform signed native index audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Uniform signed native mixed index joint audit passed for {names.size} declarations."
