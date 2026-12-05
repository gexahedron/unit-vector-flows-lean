module

public import JainFirst.Pairwise.HamiltonianImageContinuationChartEnergy
import all JainFirst.Pairwise.HamiltonianImageContinuationChartEnergy
import Lean

/-! Exhaustive actual-origin and recursive-axiom audit of the original local
continuation density and compact-energy convergence, with explicit exported-head guards. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let expected : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.HamiltonianImageContinuationChartEnergy, #[
      `JainFirst.Floer.tendstoLocallyUniformlyOn_continuationDensity_of_chartC1,
      `JainFirst.Floer.tendsto_setIntegral_continuationDensity_of_chartC1])]
  unless expected.size == 1 && expected.foldl (fun n e ↦ n + e.2.size) 0 == 2 do
    throwError "Expected one implementation owner and two public theorems"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (owner, required) in expected do
    unless fullEnv.header.moduleNames.contains owner do
      throwError "Missing implementation owner: {owner}"
    unless env.imports.any (fun i ↦ i.module == owner && i.isExported) &&
        env.imports.any (fun i ↦ i.module == owner && i.importAll) do
      throwError "Owner needs both public and import-all imports: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
      ).qsort Name.quickLt
    if names.isEmpty then
      throwError "Empty actual-origin inventory: {owner}"
    for name in required do
      unless publicEnv.contains name && names.contains name && !isPrivateName name do
        throwError "Missing, private or wrong-owner public theorem: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError "Required declaration is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unexpected recursive axiom in {name}: {axiomName}"
      let row := Json.mkObj [
        ("module", toJson owner.toString),
        ("name", toJson name.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CONTINUATION_CHART_ENERGY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("required_public", toJson required.size)]
    logInfo m!"CONTINUATION_CHART_ENERGY_ORIGIN {summary.compress}"
