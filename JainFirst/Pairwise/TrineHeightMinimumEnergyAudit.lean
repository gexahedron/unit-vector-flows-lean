module

public import JainFirst.Pairwise.TrineHeightMinimumEnergy
import all JainFirst.Pairwise.TrineHeightMinimumEnergy
import Lean

/-! Exhaustive origin-module audit of the attained actual energy minimum. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_fixedEnds_minimum_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_fixedEnds_minimum_energy

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_minimum_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_minimum_energy

/-- info: 'JainFirst.Pairwise.TrineAmbient.prescribedHeight_nonstationary_empty_or_minimum_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.prescribedHeight_nonstationary_empty_or_minimum_energy

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleName := `JainFirst.Pairwise.TrineHeightMinimumEnergy
  unless env.header.moduleNames.contains moduleName do
    throwError m!"Actual minimum-energy module was not imported: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
  if names.isEmpty then
    throwError m!"Actual minimum-energy audit found no declarations"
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
    logInfo m!"TRINE_MINIMUM_ENERGY_AXIOMS {entry.compress}"
  logInfo m!"Attained actual energy-minimum audit passed for {names.size} declarations."
