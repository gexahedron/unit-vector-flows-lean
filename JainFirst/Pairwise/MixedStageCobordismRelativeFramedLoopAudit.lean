module

public import JainFirst.Pairwise.MixedStageCobordismRelativeFramedLoop
import all JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantGauge
import all JainFirst.Pairwise.MixedStageCobordismRelativeFramedLoop
import Lean

/-! Guards for the exact axial determinant splice and its genuine based loop. -/

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeDeterminantGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeDeterminantGauge

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativePhase_axial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativePhase_axial

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeFramedLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeFramedLoop

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantGauge,
    `JainFirst.Pairwise.MixedStageCobordismRelativeFramedLoop]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Framed-loop audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Framed-loop audit passed for {names.size} declarations."
