module

public import JainFirst.Pairwise.MixedStageCobordismRelativeBoundaryLoop
import all JainFirst.Pairwise.MixedStageCobordismRelativeComplexFrame
import all JainFirst.Pairwise.MixedStageCobordismRelativeTracePlanes
import all JainFirst.Pairwise.MixedStageCobordismRelativeBoundaryLoop
import Lean

/-! Guards for the literal fixed-boundary weighted trace readout and its full signed loop. -/

/-- info: 'JainFirst.Pairwise.continuous_mixedStageCobordismRelativeComplexFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.continuous_mixedStageCobordismRelativeComplexFrame

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeComplexFrame_eq_of_matrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeComplexFrame_eq_of_matrix_eq

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeComplexFrame_map_tracePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeComplexFrame_map_tracePlane

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeBoundaryLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeBoundaryLoop

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativeComplexFrame,
    `JainFirst.Pairwise.MixedStageCobordismRelativeTracePlanes,
    `JainFirst.Pairwise.MixedStageCobordismRelativeBoundaryLoop]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Physical boundary-loop audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Physical boundary-loop audit passed for {names.size} declarations."
