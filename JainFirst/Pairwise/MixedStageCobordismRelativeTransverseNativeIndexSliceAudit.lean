module

public import JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndexSlice
import JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndexAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativePhysicalSlice
import all JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionZero
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndexSlice
import all JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndexSlice
import Lean

/-! The physical slice and full weighted signed Maslov comparison on the same sections. -/

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeNativeSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeNativeSection_zero

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativePhysicalSliceAt_of_actualEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativePhysicalSliceAt_of_actualEnd

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualNativeIndex_withPhysicalSlices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualNativeIndex_withPhysicalSlices

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeTransverseNativeIndex_withPhysicalSlices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeTransverseNativeIndex_withPhysicalSlices

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionZero,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhysicalSlice,
    `JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndexSlice,
    `JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndexSlice]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"The same-section signed-index slice audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Same-section signed-index slice joint audit passed for {names.size} declarations."
