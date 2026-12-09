module

public import JainFirst.Pairwise.MixedStageCobordismRelativeSelectedNativeIndex
import JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndexSliceAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians
import all JainFirst.Pairwise.MixedStageCobordismRelativeSelectedNativeIndex
import Lean

/-! Joint audit of the selected literal cylindrical supports and their actual physical index. -/

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeLowerEmbedding_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeLowerEmbedding_isLagrangian

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeUpperEmbedding_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeUpperEmbedding_isLagrangian

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeSelectedNativeIndex_withPhysicalSlices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeSelectedNativeIndex_withPhysicalSlices

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians,
    `JainFirst.Pairwise.MixedStageCobordismRelativeSelectedNativeIndex]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Selected literal cylindrical signed-index audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Selected literal cylindrical signed-index joint audit passed for {names.size} declarations."
