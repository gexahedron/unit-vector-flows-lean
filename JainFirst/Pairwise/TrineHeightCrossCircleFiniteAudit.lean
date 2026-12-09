module

import all JainFirst.Pairwise.TrineHeightCrossCircleSymmetry
import all JainFirst.Pairwise.TrineHeightCrossCircleFinite
import all JainFirst.Pairwise.TrineKleinHilbertHeightCrossCircleFinite
import Lean

/-! Exhaustive origin-module audit, including private and generated declarations. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_crossCircle_energy_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_crossCircle_energy_finite

/-- info: 'JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_crossCircle_energy_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeTorusWeights.exists_nativeHeight_family_uniform_crossCircle_energy_finite

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_crossCircle_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_crossCircle_finite

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightCrossCircleSymmetry,
    `JainFirst.Pairwise.TrineHeightCrossCircleFinite,
    `JainFirst.Pairwise.TrineKleinHilbertHeightCrossCircleFinite]
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Origin-module audit did not import {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"Origin-module audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let moduleName := env.header.moduleNames[(env.getModuleIdxFor? name).get!.toNat]!
    let row := Json.mkObj [
      ("module", toJson moduleName.toString),
      ("name", toJson name.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"TRINE_CROSS_CIRCLE48_AXIOMS {row.compress}"
  logInfo m!"Origin-module audit passed for {names.size} declarations."
