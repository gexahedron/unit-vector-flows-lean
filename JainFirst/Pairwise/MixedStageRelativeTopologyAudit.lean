module

public import JainFirst.Pairwise.MixedStageRelativeNativeFrame
public import JainFirst.Pairwise.MixedStageRelativeNativeMaslovLoop
public import JainFirst.Pairwise.MixedStageRelativeEuclideanReadout
public import JainFirst.Pairwise.MixedStageRelativeEndpointPlanes
public import JainFirst.Pairwise.MixedStageCobordismDiscClassPlanarReduction
public import JainFirst.Pairwise.MixedStageCobordismRelativeProductTangents
import all JainFirst.Pairwise.MixedStageRelativeNativeFrame
import all JainFirst.Pairwise.MixedStageRelativeNativeMaslovLoop
import all JainFirst.Pairwise.MixedStageRelativeEuclideanReadout
import all JainFirst.Pairwise.MixedStageRelativeEndpointPlanes
import all JainFirst.Pairwise.MixedStageCobordismDiscClassPlanarReduction
import all JainFirst.Pairwise.MixedStageCobordismRelativeProductTangents
import Lean

/-! Guards and full audit for the actual mixed boundary frames and relative determinant geometry. -/

/-- info: 'JainFirst.Pairwise.mixedStageRelativeComplexFrame_map_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageRelativeComplexFrame_map_plane

/-- info: 'JainFirst.Pairwise.mixedStageRelativeAlignedFrame_eq_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageRelativeAlignedFrame_eq_end

/-- info: 'JainFirst.Pairwise.mixedStageRelativeNativeMaslov_eq_boundaryDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageRelativeNativeMaslov_eq_boundaryDegree

/-- info: 'JainFirst.Pairwise.exists_mixedStageRelative_unitaryEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageRelative_unitaryEnds

/-- info: 'JainFirst.Pairwise.mixedStageRelativeNativeMaslov_eq_euclideanBoundaryDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageRelativeNativeMaslov_eq_euclideanBoundaryDegree

/-- info: 'JainFirst.Pairwise.mixedStageRelativeEndpointModel_map_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageRelativeEndpointModel_map_plane

/-- info: 'JainFirst.Pairwise.mixedStageCobordismLowerProjectionPair_comp_inclusion_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismLowerProjectionPair_comp_inclusion_homology

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelative_upperComplexTangent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelative_upperComplexTangent_eq

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelative_upperComplexTangent_isRealForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelative_upperComplexTangent_isRealForm

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageRelativeNativeFrame,
    `JainFirst.Pairwise.MixedStageRelativeNativeMaslovLoop,
    `JainFirst.Pairwise.MixedStageRelativeEuclideanReadout,
    `JainFirst.Pairwise.MixedStageRelativeEndpointPlanes,
    `JainFirst.Pairwise.MixedStageCobordismDiscClassPlanarReduction,
    `JainFirst.Pairwise.MixedStageCobordismRelativeProductTangents]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Mixed relative geometry audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Mixed relative geometry axiom audit passed for {names.size} declarations."
