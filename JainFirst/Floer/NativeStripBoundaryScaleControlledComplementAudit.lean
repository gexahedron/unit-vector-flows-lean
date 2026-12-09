module

public import JainFirst.Floer.NativeStripBoundaryScaleControlledComplement
import all JainFirst.Floer.NativeStripBoundaryScaleControlledComplement
import Lean

/-! Declaration and axiom audit for same-witness exterior metric control. -/

#check @JainFirst.Floer.V4.controlled_lowerPatchSeam_dist_lt
#print axioms JainFirst.Floer.V4.controlled_lowerPatchSeam_dist_lt
#check @JainFirst.Floer.V4.exists_eventually_actualStrip_lowerRectSeam_controlled_dist
#print axioms JainFirst.Floer.V4.exists_eventually_actualStrip_lowerRectSeam_controlled_dist
#check @JainFirst.Floer.V4.exists_eventually_actualStrip_lowerDisc_class_difference_controlled
#print axioms JainFirst.Floer.V4.exists_eventually_actualStrip_lowerDisc_class_difference_controlled

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Floer.NativeStripBoundaryScaleControlledComplement
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Controlled-complement module missing from audit: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson moduleName.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"CONTROLLED_COMPLEMENT_AXIOMS {entry.compress}"
  logInfo m!"Controlled-complement axiom audit passed for {names.size} declarations."
