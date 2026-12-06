module

public import JainFirst.Imports.PaperLib.TransitionCocycle
import all JainFirst.Imports.PaperLib.TransitionCocycle
public import JainFirst.Analysis.RegularQuotientTransitionCocycle
import all JainFirst.Analysis.RegularQuotientTransitionCocycle
import Lean

/-! Exhaustive origin, public-head and recursive-axiom audit of the selective
PaperLib port and its same-record quotient adapter. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let expected : Array (Name × Array Name) := #[
    (`JainFirst.Imports.PaperLib.TransitionCocycle, #[
      `JainFirst.PaperLib.partialEquiv_transition_source,
      `JainFirst.PaperLib.partialEquiv_transition_restr_image,
      `JainFirst.PaperLib.partialEquiv_transition_cocycle,
      `JainFirst.PaperLib.partialEquiv_transition_cocycle_image,
      `JainFirst.PaperLib.partialEquiv_transition_cocycle_of_overlap,
      `JainFirst.PaperLib.transition_source,
      `JainFirst.PaperLib.transition_cocycle,
      `JainFirst.PaperLib.transition_cocycle_of_overlap]),
    (`JainFirst.Analysis.RegularQuotientTransitionCocycle, #[
      `JainFirst.Analysis.RegularQuotientCoordinates.transition_source,
      `JainFirst.Analysis.RegularQuotientCoordinates.transition_cocycle,
      `JainFirst.Analysis.RegularQuotientCoordinates.transition_cocycle_of_overlap,
      `JainFirst.Analysis.RegularQuotientCoordinates.transition_representatives])]
  unless expected.size == 2 && expected.foldl (fun n e ↦ n + e.2.size) 0 == 12 do
    throwError "Expected two implementation owners and twelve public theorems"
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
      logInfo m!"PAPERLIB_REUSE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("required_public", toJson required.size)]
    logInfo m!"PAPERLIB_REUSE_ORIGIN {summary.compress}"

/-- The middle-chart restriction is necessary even for identity charts on ℝ.
Adapted from PaperLib's `not_eqOnSource_triple_ofSet_real` at the pinned revision. -/
example :
    ¬ ((((OpenPartialHomeomorph.refl ℝ).symm.trans
          (OpenPartialHomeomorph.ofSet (Set.Ioo (0 : ℝ) 1) isOpen_Ioo)).trans
        ((OpenPartialHomeomorph.ofSet (Set.Ioo (0 : ℝ) 1) isOpen_Ioo).symm.trans
          (OpenPartialHomeomorph.refl ℝ))) ≈
      (OpenPartialHomeomorph.refl ℝ).symm.trans (OpenPartialHomeomorph.refl ℝ)) := by
  intro h
  have hmem : (0 : ℝ) ∈
      ((OpenPartialHomeomorph.refl ℝ).symm.trans
        (OpenPartialHomeomorph.refl ℝ)).source := by
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
    exact Set.mem_univ (0 : ℝ)
  rw [← h.source_eq, JainFirst.PaperLib.transition_source] at hmem
  exact lt_irrefl (0 : ℝ) hmem.2.1
