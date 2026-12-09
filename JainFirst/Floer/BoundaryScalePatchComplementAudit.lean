module

import all JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.Floer.BoundaryScaleRectangleComplement
import all JainFirst.Floer.NativeStripBoundaryScaleComplement
import Lean

/-- info: 'JainFirst.StripPrism.patchRectangleClass_diff_transverse_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripPrism.patchRectangleClass_diff_transverse_cut

/-- info: 'JainFirst.Floer.exists_lowerRectangle_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.exists_lowerRectangle_complement

/-- info: 'JainFirst.Floer.V4.exists_eventually_actualStrip_lowerDiscComplement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_eventually_actualStrip_lowerDiscComplement

open Lean Elab Command

/-! Check private helpers and generated declarations as well as the public guards. -/
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.BoundaryScaleTransversePrism,
    `JainFirst.Floer.BoundaryScaleRectangleComplement,
    `JainFirst.Floer.NativeStripBoundaryScaleComplement]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Physical lower patch complement module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Physical lower patch complement audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Physical lower patch complement axiom audit passed for {names.size} declarations."
