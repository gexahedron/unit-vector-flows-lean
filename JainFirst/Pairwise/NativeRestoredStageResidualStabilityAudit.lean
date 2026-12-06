module

public import JainFirst.Imports.PaperLib.NewtonResidual
import all JainFirst.Imports.PaperLib.NewtonResidual
public import JainFirst.Pairwise.NativeRestoredStageResidualStability
import all JainFirst.Pairwise.NativeRestoredStageResidualStability
import Lean

/-! Exhaustive origin, public-head and recursive-axiom audit of the selective
Newton residual estimate and its same-correction native applications. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let expected : Array (Name × Array Name) := #[
    (`JainFirst.Imports.PaperLib.NewtonResidual, #[
      `JainFirst.PaperLib.norm_sub_slice_zero_bounds]),
    (`JainFirst.Pairwise.NativeRestoredStageResidualStability, #[
      `JainFirst.Pairwise.NativeRestoredStage.RestoredStageCorrectionData.residual_stability,
      `JainFirst.Pairwise.NativeRestoredStage.tendsto_retainedTrial_sub_correction_of_residual,
      `JainFirst.Pairwise.NativeRestoredStage.eventually_retainedTrial_physical_displacement_of_residual])]
  unless expected.size == 2 && expected.foldl (fun n e ↦ n + e.2.size) 0 == 4 do
    throwError "Expected two implementation owners and four public theorems"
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
      logInfo m!"PAPERLIB_NEWTON_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("required_public", toJson required.size)]
    logInfo m!"PAPERLIB_NEWTON_ORIGIN {summary.compress}"

/-- The slice condition cannot be dropped. Projection onto the first
coordinate has two distinct zeros differing in its kernel, and their
right-inverse residual is zero. -/
example :
    let f : ℝ × ℝ → ℝ := Prod.fst
    let Q : ℝ → ℝ × ℝ := fun t ↦ (t, 0)
    let x : ℝ × ℝ := (0, 0)
    let y : ℝ × ℝ := (0, 1)
    f x = 0 ∧ f y = 0 ∧ y ∉ Set.range Q ∧ ¬ ‖x - y‖ ≤ 2 * ‖Q (f y)‖ := by
  norm_num [Prod.norm_def]
