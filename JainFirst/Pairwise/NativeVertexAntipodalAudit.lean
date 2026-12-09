module

public import JainFirst.Pairwise.NativeHeightCompletedReversal

/-! Check every declaration in the actual antipodal degree, character, fixed-end
carrier, and completed count cancellation modules. -/

#print axioms JainFirst.Pairwise.NativeTorusWeights.diagonalRelativeDegree_antipode
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeTorusPoleDegree_antipode
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeTorusDegrees_antipode
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativePolygonEvaluation_antipode_closed
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativePolygonWeight_antipode_scalar
#print axioms JainFirst.Floer.StripAntiSymmetry.fixedEndIsolatedHomeomorph_ne_self
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeightCompletedReversal_scalar
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeHeightCompletedReversal_count_eq_zero

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.NativeVertexAntipodalDegrees,
    `JainFirst.Pairwise.NativeVertexAntipodalCharacter,
    `JainFirst.Native.StripReversalFixedEnds,
    `JainFirst.Pairwise.NativeHeightCompletedReversal]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Antipodal character module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Antipodal character audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual antipodal degree, character, carrier, and completed-count axiom audit passed for {names.size} declarations."
