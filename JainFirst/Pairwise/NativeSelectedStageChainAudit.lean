module

public import JainFirst.Pairwise.NativeSelectedStageChainClass
public import JainFirst.Pairwise.NativeSelectedStageChainMaslov
public import JainFirst.Pairwise.NativeSelectedStageChainEnergy
public import JainFirst.Pairwise.NativeSelectedStageChainConcentration
public import JainFirst.Pairwise.NativeSelectedStageChainProfiles
import all JainFirst.Pairwise.NativeSelectedStageChainClass
import all JainFirst.Pairwise.NativeSelectedStageChainMaslov
import all JainFirst.Pairwise.NativeSelectedStageChainEnergy
import all JainFirst.Pairwise.NativeSelectedStageChainConcentration
import all JainFirst.Pairwise.NativeSelectedStageChainProfiles
import Lean

/-!
Exhaustive actual-origin and exported-head audit of native matched-chain
class, determinant Maslov, physical energy, and actual concentration bounds.
Every private and generated
declaration owned by the implementation modules is audited recursively.
Only the three standard axioms are allowed.  Source and output artifact
hashes are bound externally by the strict compiler receipts.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.PolygonClass.map_boundary_zero,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.sum_endpoint_differences,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.chordEndChain,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, false),
    (`JainFirst.Pairwise.NativeSelectedStageChain.strip_boundary,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.chain_boundary,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.difference_boundary_zero,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.closedDifference,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, false),
    (`JainFirst.Pairwise.NativeSelectedStageChain.nativeClassUnrelabel_boundary_zero,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.stagePairClass_boundary_zero,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.stageClosedDifference,
      `JainFirst.Pairwise.NativeSelectedStageChainClass, false),
    (`JainFirst.Pairwise.NativeSelectedStageChain.exists_discClasses_of_closed,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslov, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.stageClosedClass,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslov, false),
    (`JainFirst.Pairwise.NativeSelectedStageChain.exists_discClasses_and_maslov_of_closed,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslov, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.closedClass_maslov_eq_two_sum_graphDegree,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslov, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.difference_maslov_eq_two_sum_graphDegree,
      `JainFirst.Pairwise.NativeSelectedStageChainMaslov, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.finalFrame_character_difference,
      `JainFirst.Pairwise.NativeSelectedStageChainEnergy, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.finalFrame_area_difference,
      `JainFirst.Pairwise.NativeSelectedStageChainEnergy, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.energy_sub_eq_two_pi_mul_graphDegree,
      `JainFirst.Pairwise.NativeSelectedStageChainEnergy, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.energy_sub_eq_pi_mul_closedMaslov,
      `JainFirst.Pairwise.NativeSelectedStageChainEnergy, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.mass_deficit_le_pi_mul_closedMaslov,
      `JainFirst.Pairwise.NativeSelectedStageChainEnergy, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.sum_cost_eq_pi_mul_charge,
      `JainFirst.Pairwise.NativeSelectedStageChainConcentration, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.selectedProfiles_charge_le_closedMaslov,
      `JainFirst.Pairwise.NativeSelectedStageChainConcentration, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.selectedProfiles_no_concentration_of_closedMaslov_lt_two,
      `JainFirst.Pairwise.NativeSelectedStageChainConcentration, true),
    (`JainFirst.Pairwise.NativeSelectedStageChain.ordinaryStage_fixedIndex_profiles_with_closedMaslov_budget,
      `JainFirst.Pairwise.NativeSelectedStageChainProfiles, true)]
  unless required.size == 24 do
    throwError "Native chain audit must check exactly twenty-four public heads"
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeSelectedStageChainClass,
    `JainFirst.Pairwise.NativeSelectedStageChainMaslov,
    `JainFirst.Pairwise.NativeSelectedStageChainEnergy,
    `JainFirst.Pairwise.NativeSelectedStageChainConcentration,
    `JainFirst.Pairwise.NativeSelectedStageChainProfiles]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native chain implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native chain owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native chain owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Native chain actual-origin inventory is empty: {owner}"
    let ownerRequired := required.filter (fun row ↦ row.2.1 == owner)
    for (name, _, isTheorem) in ownerRequired do
      if seen.contains name then
        throwError m!"Duplicate native chain public head: {name}"
      seen := seen.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native chain public head: {name}"
      if isPrivateName name then
        throwError m!"Required native chain head is private: {name}"
      unless names.contains name do
        throwError m!"Required native chain head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) =>
        unless isTheorem do throwError m!"Required native chain definition is a theorem: {name}"
      | some (.defnInfo _) =>
        if isTheorem then throwError m!"Required native chain theorem is a definition: {name}"
      | _ => throwError m!"Unexpected native chain declaration kind: {name}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native chain axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownerRequired.any (fun row ↦ row.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_CHAIN_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson ownerRequired.size),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_CHAIN_ORIGIN {summary.compress}"
  unless seen.size == required.size do
    throwError "Native chain required-head inventory has an unrecognized owner"
