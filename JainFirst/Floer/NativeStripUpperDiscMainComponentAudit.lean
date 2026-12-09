module

public import JainFirst.Floer.NativeStripUpperDiscMainComponent
import all JainFirst.Floer.NativeStripUpperDiscMainComponent
import Lean

/-! Exhaustive declaration and axiom audit for actual upper-disc main-class conservation. -/

#check @JainFirst.Floer.squareHalfTurn_dist
#print axioms JainFirst.Floer.squareHalfTurn_dist
#check @JainFirst.Floer.V4.squareHalfTurn_mem_nativeUpperDiscExterior
#print axioms JainFirst.Floer.V4.squareHalfTurn_mem_nativeUpperDiscExterior
#check @JainFirst.Floer.V4.eventually_actualStrip_upperDisc_class_eq_main_add_disc
#print axioms JainFirst.Floer.V4.eventually_actualStrip_upperDisc_class_eq_main_add_disc

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Floer.NativeStripUpperDiscMainComponent
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Upper main-component module missing from audit: {moduleName}"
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
    logInfo m!"NATIVE_UPPER_MAIN_COMPONENT_AXIOMS {entry.compress}"
  logInfo m!"Upper main-component axiom audit passed for {names.size} declarations."
