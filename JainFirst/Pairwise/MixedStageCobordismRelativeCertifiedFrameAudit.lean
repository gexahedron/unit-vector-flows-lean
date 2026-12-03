module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualLoop
public import JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison
import JainFirst.Pairwise.MixedStageRelativeNativeDeterminantAudit
import JainFirst.Pairwise.MixedStageCobordismRelativeBoundaryLoopAudit
import all JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation
import all JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation
import all JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualLoop
import all JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison
import Lean

/-! Joint audit of the selected actual frame, its fixed round model, and the native signed loop. -/

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeCertifiedSphereFrame_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeCertifiedSphereFrame_intertwines

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeCertifiedSphereFrame_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeCertifiedSphereFrame_area

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeProductRotationFrame_roundReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeProductRotationFrame_roundReadout

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeProductRotationFrame_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeProductRotationFrame_area

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeCertifiedRoundFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeCertifiedRoundFrame

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeActualLoop

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativeUnitaryComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_mixedStageCobordismRelativeUnitaryComparison

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativeComparison_map_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCobordismRelativeComparison_map_plane

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := #[`JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation,
    `JainFirst.Pairwise.MixedStageCobordismRelativeProductRotation,
    `JainFirst.Pairwise.MixedStageCobordismRelativeCertifiedRoundFrame,
    `JainFirst.Pairwise.MixedStageCobordismRelativeActualLoop,
    `JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Certified round-frame audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Certified round-frame joint audit passed for {names.size} declarations."
