module

public import JainFirst.Pairwise.TrineHeightIndexTwoCompactness
public import JainFirst.Pairwise.TrineHeightIndexTwoProfilesSelected
public import JainFirst.Pairwise.TrineHeightIndexTwoCompactnessSmooth
import all JainFirst.Pairwise.TrineHeightIndexTwoProfiles
import all JainFirst.Pairwise.TrineHeightBrokenBoundaryFinite
import all JainFirst.Pairwise.TrineHeightIndexTwoCompactness
import all JainFirst.Pairwise.TrineHeightIndexTwoProfilesSelected
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceFlow
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergence
import all JainFirst.Pairwise.TrineHeightIndexTwoCompactnessSmooth
import Lean

/-! Exhaustive origin-module audit of the actual index-two and smooth-profile conclusions. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexed_profile_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexed_profile_chain

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_brokenPairs_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_brokenPairs_finite

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_compactness_alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_compactness_alternative

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_selected_indexTwo_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_selected_indexTwo_chain

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfile_smooth_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfile_smooth_convergence

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineHeightIndexedProfileChain.exists_brokenStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineHeightIndexedProfileChain.exists_brokenStrip

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_smooth_breaking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_smooth_breaking

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let moduleNames : Array Name := #[
    `JainFirst.Pairwise.TrineHeightIndexTwoProfiles,
    `JainFirst.Pairwise.TrineHeightBrokenBoundaryFinite,
    `JainFirst.Pairwise.TrineHeightIndexTwoCompactness,
    `JainFirst.Pairwise.TrineHeightIndexTwoProfilesSelected,
    `JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous,
    `JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceFlow,
    `JainFirst.Pairwise.TrineHeightProfileSmoothConvergence,
    `JainFirst.Pairwise.TrineHeightIndexTwoCompactnessSmooth]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for moduleName in moduleNames do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Index-two origin module was not imported: {moduleName}"
    let names := env.constants.fold (init := #[]) fun acc name _ ↦
      match env.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if env.header.moduleNames[idx.toNat]! == moduleName then acc.push name else acc
    if names.isEmpty then
      throwError m!"Index-two audit found no declarations in {moduleName}"
    for name in names do
      let some idx := env.getModuleIdxFor? name | throwError m!"Missing origin: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected axiom in {name}: {axiomName}"
      let entry := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
        ("private", toJson (isPrivateName name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"TRINE_INDEX_TWO_COMPACTNESS_AXIOMS {entry.compress}"
    logInfo m!"Actual index-two audit passed for {names.size} declarations in {moduleName}."
