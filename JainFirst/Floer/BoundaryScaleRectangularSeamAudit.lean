module

import all JainFirst.Floer.BoundaryScaleNeckContraction
import all JainFirst.Floer.BoundaryScaleCompactSeam
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam
import Lean

/-- info: 'JainFirst.Floer.exists_signedSquare_lower_patch_neck_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_signedSquare_lower_patch_neck_contraction

/-- info: 'JainFirst.Floer.exists_signedSquare_lower_compactSeam_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_signedSquare_lower_compactSeam_contraction

/-- info: 'JainFirst.Floer.V4.exists_eventually_actualStrip_lowerRectSeam_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_eventually_actualStrip_lowerRectSeam_contraction

open Lean Elab Command

/-! Check private helpers and generated declarations as well as the public guards. -/
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.BoundaryScaleNeckContraction,
    `JainFirst.Floer.BoundaryScaleCompactSeam,
    `JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Lower physical seam module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Lower physical seam audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Lower physical seam axiom audit passed for {names.size} declarations."
