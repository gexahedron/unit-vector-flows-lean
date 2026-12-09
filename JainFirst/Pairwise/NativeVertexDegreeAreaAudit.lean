module

public import JainFirst.Pairwise.NativeHeightDegreeSupport
import all JainFirst.Pairwise.NativeTorusDegreeArea
import all JainFirst.Pairwise.NativeVertexDegreeArea
import all JainFirst.Pairwise.NativeHeightDegreeSupport
import Lean

/-! Source-aware audit of the actual native area, degree and height support. -/

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeEquatorRelativeArea_eq_nativeTorusDegrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeEquatorRelativeArea_eq_nativeTorusDegrees

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativePolygonArea_eq_degree_of_boundary_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativePolygonArea_eq_degree_of_boundary_zero

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeStrip_energy_sub_eq_degree_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeStrip_energy_sub_eq_degree_sub

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeHeightIsolatedDegree_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeHeightIsolatedDegree_bddBelow

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.nativeHeightIsolatedDegree_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.nativeHeightIsolatedDegree_support

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.NativeTorusDegreeArea,
    `JainFirst.Pairwise.NativeVertexDegreeArea,
    `JainFirst.Pairwise.NativeHeightDegreeSupport]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Native area-degree audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Native area-degree audit passed for {names.size} declarations."
