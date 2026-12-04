module

public import JainFirst.Pairwise.NativeHeightTrineFibre
public import JainFirst.Pairwise.NativeHeightTrineCounts
public import JainFirst.Pairwise.NativeHeightTrineSelected
public import JainFirst.Pairwise.NativeHeightTrineBoundaryPotentials
import all JainFirst.Pairwise.NativeHeightTrineFibre
import all JainFirst.Pairwise.NativeHeightTrineCounts
import all JainFirst.Pairwise.NativeHeightTrineSelected
import all JainFirst.Pairwise.NativeHeightTrineBoundaryPotentials
import Lean

/-! Exhaustive actual-origin, explicit exported-head and recursive standard-three-axiom audit of the true native lower height-trine fibres, original coefficients, same selected datum and both shared-background boundary potentials. Every private/generated originating declaration is included; analytic endpoints and gluing are separate -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeHeightTrineFibre, #[
      `JainFirst.Pairwise.NativeHeightTrine.relativeFibreEquiv,
      `JainFirst.Pairwise.NativeHeightTrine.relativeFibreEquiv_class,
      `JainFirst.Pairwise.NativeHeightTrine.evaluationEquiv,
      `JainFirst.Pairwise.NativeHeightTrine.evaluationEquiv_class,
      `JainFirst.Pairwise.NativeHeightTrine.finite_evaluationFiber,
      `JainFirst.Pairwise.NativeHeightTrine.card_evaluationFiber,
      `JainFirst.Pairwise.NativeHeightTrine.nativeMaslov_diagonalBasis,
      `JainFirst.Pairwise.NativeHeightTrine.classEvaluationHomeomorph,
      `JainFirst.Pairwise.NativeHeightTrine.classEvaluationHomeomorph_apply,
      `JainFirst.Pairwise.NativeHeightTrine.card_classFiber,
      `JainFirst.Pairwise.NativeHeightTrine.classFiber_nonempty_iff,
      `JainFirst.Pairwise.NativeHeightTrine.sum_evaluationFiber,
      `JainFirst.Pairwise.NativeHeightTrine.potential_eq_sum]),
    (`JainFirst.Pairwise.NativeHeightTrineCounts, #[
      `JainFirst.Pairwise.NativeHeightTrine.globalToNativePair,
      `JainFirst.Pairwise.NativeHeightTrine.globalToNativePair_eq_id,
      `JainFirst.Pairwise.NativeHeightTrine.physicalClassToNative_eq_map,
      `JainFirst.Pairwise.NativeHeightTrine.physicalClassToNative_eq,
      `JainFirst.Pairwise.NativeHeightTrine.boundaryWeight_eq_character,
      `JainFirst.Pairwise.NativeHeightTrine.boundaryWeight_diagonalBasis,
      `JainFirst.Pairwise.NativeHeightTrine.boundaryWeight_inverse_diagonalBasis,
      `JainFirst.Pairwise.NativeHeightTrine.boundaryBrane,
      `JainFirst.Pairwise.NativeHeightTrine.boundaryBrane_evaluate,
      `JainFirst.Pairwise.NativeHeightTrine.boundaryBrane_diagonalBasis,
      `JainFirst.Pairwise.NativeHeightTrine.nativeWeightedCount,
      `JainFirst.Pairwise.NativeHeightTrine.nativeWeightedCount_eq_sum,
      `JainFirst.Pairwise.NativeHeightTrine.nativeWeightedCount_eq_round,
      `JainFirst.Pairwise.NativeHeightTrine.potential_eq_nativeWeightedCount,
      `JainFirst.Pairwise.NativeHeightTrine.nativeWeightedCount_eq_zero,
      `JainFirst.Pairwise.NativeHeightTrine.potential_eq_zero,
      `JainFirst.Pairwise.NativeHeightTrine.potential_inverse_circulation_eq_zero]),
    (`JainFirst.Pairwise.NativeHeightTrineSelected, #[
      `JainFirst.Pairwise.NativeHeightTrine.structureEvaluationEquiv,
      `JainFirst.Pairwise.NativeHeightTrine.structureEvaluationEquiv_class,
      `JainFirst.Pairwise.NativeHeightTrine.frozenEvaluationEquiv,
      `JainFirst.Pairwise.NativeHeightTrine.frozenEvaluationEquiv_class,
      `JainFirst.Pairwise.NativeHeightTrine.finite_frozenEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTrine.card_frozenEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTrine.selectedEvaluationEquiv,
      `JainFirst.Pairwise.NativeHeightTrine.selectedEvaluationEquiv_class,
      `JainFirst.Pairwise.NativeHeightTrine.finite_selectedEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTrine.card_selectedEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTrine.card_selectedClassFiber,
      `JainFirst.Pairwise.NativeHeightTrine.selectedClassFiber_nonempty_iff,
      `JainFirst.Pairwise.NativeHeightTrine.sum_selectedEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTrine.selectedPotential_eq_sum,
      `JainFirst.Pairwise.NativeHeightTrine.selectedNativeWeightedCount,
      `JainFirst.Pairwise.NativeHeightTrine.selectedNativeWeightedCount_eq_sum,
      `JainFirst.Pairwise.NativeHeightTrine.selectedNativeWeightedCount_eq_round,
      `JainFirst.Pairwise.NativeHeightTrine.selectedPotential_eq_nativeWeightedCount,
      `JainFirst.Pairwise.NativeHeightTrine.selectedNativeWeightedCount_eq_zero,
      `JainFirst.Pairwise.NativeHeightTrine.selectedPotential_eq_zero,
      `JainFirst.Pairwise.NativeHeightTrine.selectedPotential_inverse_circulation_eq_zero]),
    (`JainFirst.Pairwise.NativeHeightTrineBoundaryPotentials, #[
      `JainFirst.Pairwise.NativeHeightTrine.boundaryBranes,
      `JainFirst.Pairwise.NativeHeightTrine.boundaryBackground_eq_original,
      `JainFirst.Pairwise.NativeHeightTrine.boundaryBranes_evaluate,
      `JainFirst.Pairwise.NativeHeightTrine.finite_selectedBoundaryFibre,
      `JainFirst.Pairwise.NativeHeightTrine.selectedBoundaryPotential_eq_zero,
      `JainFirst.Pairwise.NativeHeightTrine.selectedBoundaryPotential_inverse_eq_zero,
      `JainFirst.Pairwise.NativeHeightTrine.selectedBoundaryPotentials_cancel,
      `JainFirst.Pairwise.NativeHeightTrine.selectedBoundaryPotentials_inverse_cancel])]
  unless owners.size == 4 do
    throwError "Native height trine audit must have exactly 4 implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate native height trine owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native height trine implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native height trine owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native height trine owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty native height trine actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate native height trine required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native height trine public head: {name}"
      if isPrivateName name then
        throwError m!"Native height trine required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Native height trine public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native height trine axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_HEIGHT_TRINE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_HEIGHT_TRINE_ORIGIN {summary.compress}"
  unless seenRequired.size == 59 do
    throwError "Native height trine audit must check exactly 59 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_HEIGHT_TRINE_SUMMARY {summary.compress}"
