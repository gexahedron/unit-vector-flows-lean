module

public import JainFirst.Floer.NativeStripBoundaryDiscMainComponent
import all JainFirst.Floer.NativeStripBoundaryDiscMainComponent
import Lean

/-! Declaration and axiom audit for the actual lower-disc main-component class comparison. -/

#check @JainFirst.Floer.V4.nativeLowerDiscRectangle_or_exterior
#print axioms JainFirst.Floer.V4.nativeLowerDiscRectangle_or_exterior
#check @JainFirst.Floer.V4.nativeLowerDiscExterior_antitone
#print axioms JainFirst.Floer.V4.nativeLowerDiscExterior_antitone
#check @JainFirst.Floer.V4.eventually_nativeLowerDiscRectangle_subset_ball
#print axioms JainFirst.Floer.V4.eventually_nativeLowerDiscRectangle_subset_ball
#check @JainFirst.Floer.V4.eventually_actualStrip_lowerDisc_class_eq_main_add_disc
#print axioms JainFirst.Floer.V4.eventually_actualStrip_lowerDisc_class_eq_main_add_disc

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Floer.NativeStripBoundaryDiscMainComponent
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
    logInfo m!"NATIVE_DISC_MAIN_COMPONENT_AXIOMS {entry.compress}"
  logInfo m!"Controlled-complement axiom audit passed for {names.size} declarations."
