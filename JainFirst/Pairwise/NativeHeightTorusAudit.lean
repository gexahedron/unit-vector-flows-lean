module

public import JainFirst.Pairwise.NativeHeightTorusCoordinates
public import JainFirst.Pairwise.NativeHeightTorusTopology
public import JainFirst.Pairwise.NativeHeightTorusFibre
public import JainFirst.Pairwise.NativeHeightTorusSelected
public import JainFirst.Pairwise.NativeHeightTorusCounts
import all JainFirst.Pairwise.NativeHeightTorusCoordinates
import all JainFirst.Pairwise.NativeHeightTorusTopology
import all JainFirst.Pairwise.NativeHeightTorusFibre
import all JainFirst.Pairwise.NativeHeightTorusSelected
import all JainFirst.Pairwise.NativeHeightTorusCounts
import Lean

/-! Exhaustive actual-origin, explicit exported-head and recursive standard-axiom audit
of the full original marked native height-torus coordinate transport and topology,
complete true native Maslov-two fibre, same selected height datum, and actual native
coefficients. All private/generated declarations of every origin are included. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeHeightTorusCoordinates, #[
      `JainFirst.Pairwise.NativeHeightTorus.mapsToRound,
      `JainFirst.Pairwise.NativeHeightTorus.mapsToNested,
      `JainFirst.Pairwise.NativeHeightTorus.pullbackRound,
      `JainFirst.Pairwise.NativeHeightTorus.roundPoint,
      `JainFirst.Pairwise.NativeHeightTorus.nestedPoint,
      `JainFirst.Pairwise.NativeHeightTorus.boundaryEquiv,
      `JainFirst.Pairwise.NativeHeightTorus.roundDisc,
      `JainFirst.Pairwise.NativeHeightTorus.nestedDisc,
      `JainFirst.Pairwise.NativeHeightTorus.roundDisc_apply,
      `JainFirst.Pairwise.NativeHeightTorus.nestedDisc_apply,
      `JainFirst.Pairwise.NativeHeightTorus.roundDisc_class,
      `JainFirst.Pairwise.NativeHeightTorus.nestedDisc_class,
      `JainFirst.Pairwise.NativeHeightTorus.roundMarked,
      `JainFirst.Pairwise.NativeHeightTorus.nestedMarked,
      `JainFirst.Pairwise.NativeHeightTorus.roundMarked_reparametrized,
      `JainFirst.Pairwise.NativeHeightTorus.nestedMarked_reparametrized,
      `JainFirst.Pairwise.NativeHeightTorus.roundModuli,
      `JainFirst.Pairwise.NativeHeightTorus.nestedModuli,
      `JainFirst.Pairwise.NativeHeightTorus.nested_roundModuli,
      `JainFirst.Pairwise.NativeHeightTorus.round_nestedModuli,
      `JainFirst.Pairwise.NativeHeightTorus.moduliEquiv,
      `JainFirst.Pairwise.NativeHeightTorus.eval_roundModuli,
      `JainFirst.Pairwise.NativeHeightTorus.eval_nestedModuli,
      `JainFirst.Pairwise.NativeHeightTorus.classFiberEquiv]),
    (`JainFirst.Pairwise.NativeHeightTorusTopology, #[
      `JainFirst.Pairwise.NativeHeightTorus.nestedClassFiberTopology,
      `JainFirst.Pairwise.NativeHeightTorus.roundClassFiberTopology,
      `JainFirst.Pairwise.NativeHeightTorus.boundaryHomeomorph,
      `JainFirst.Pairwise.NativeHeightTorus.continuous_roundMarked,
      `JainFirst.Pairwise.NativeHeightTorus.continuous_nestedMarked,
      `JainFirst.Pairwise.NativeHeightTorus.continuous_roundModuli,
      `JainFirst.Pairwise.NativeHeightTorus.continuous_nestedModuli,
      `JainFirst.Pairwise.NativeHeightTorus.moduliHomeomorph,
      `JainFirst.Pairwise.NativeHeightTorus.moduliHomeomorph_eval,
      `JainFirst.Pairwise.NativeHeightTorus.classFiberHomeomorph]),
    (`JainFirst.Pairwise.NativeHeightTorusFibre, #[
      `JainFirst.Pairwise.NativeHeightTorus.maslovTwoFiberEquiv,
      `JainFirst.Pairwise.NativeHeightTorus.maslovTwoFiberEquiv_class,
      `JainFirst.Pairwise.NativeHeightTorus.evaluationEquiv,
      `JainFirst.Pairwise.NativeHeightTorus.evaluationEquiv_class,
      `JainFirst.Pairwise.NativeHeightTorus.finite_evaluationFiber,
      `JainFirst.Pairwise.NativeHeightTorus.card_evaluationFiber,
      `JainFirst.Pairwise.NativeHeightTorus.card_classFiber,
      `JainFirst.Pairwise.NativeHeightTorus.sum_evaluationFiber,
      `JainFirst.Pairwise.NativeHeightTorus.potential_eq_sum]),
    (`JainFirst.Pairwise.NativeHeightTorusSelected, #[
      `JainFirst.Pairwise.NativeHeightTorus.structureEvaluationEquiv,
      `JainFirst.Pairwise.NativeHeightTorus.structureEvaluationEquiv_class,
      `JainFirst.Pairwise.NativeHeightTorus.frozenEvaluationEquiv,
      `JainFirst.Pairwise.NativeHeightTorus.frozenEvaluationEquiv_class,
      `JainFirst.Pairwise.NativeHeightTorus.finite_frozenEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTorus.card_frozenEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTorus.selectedEvaluationEquiv,
      `JainFirst.Pairwise.NativeHeightTorus.selectedEvaluationEquiv_class,
      `JainFirst.Pairwise.NativeHeightTorus.finite_selectedEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTorus.card_selectedEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTorus.sum_selectedEvaluationFiber,
      `JainFirst.Pairwise.NativeHeightTorus.selectedPotential_eq_sum]),
    (`JainFirst.Pairwise.NativeHeightTorusCounts, #[
      `JainFirst.Pairwise.NativeHeightTorus.globalToNativePair,
      `JainFirst.Pairwise.NativeHeightTorus.physicalClassToNative_eq,
      `JainFirst.Pairwise.NativeHeightTorus.physicalClassToNative_hemisphere,
      `JainFirst.Pairwise.NativeHeightTorus.boundaryWeight_hemisphere,
      `JainFirst.Pairwise.NativeHeightTorus.boundaryBrane,
      `JainFirst.Pairwise.NativeHeightTorus.boundaryBrane_evaluate,
      `JainFirst.Pairwise.NativeHeightTorus.boundaryBrane_hemisphere,
      `JainFirst.Pairwise.NativeHeightTorus.nativeWeightedCount,
      `JainFirst.Pairwise.NativeHeightTorus.nativeWeightedCount_eq_sum,
      `JainFirst.Pairwise.NativeHeightTorus.potential_eq_nativeWeightedCount,
      `JainFirst.Pairwise.NativeHeightTorus.nativeWeightedCount_eq_zero,
      `JainFirst.Pairwise.NativeHeightTorus.potential_eq_zero,
      `JainFirst.Pairwise.NativeHeightTorus.selectedNativeWeightedCount,
      `JainFirst.Pairwise.NativeHeightTorus.selectedNativeWeightedCount_eq_sum,
      `JainFirst.Pairwise.NativeHeightTorus.selectedPotential_eq_nativeWeightedCount,
      `JainFirst.Pairwise.NativeHeightTorus.selectedNativeWeightedCount_eq_zero,
      `JainFirst.Pairwise.NativeHeightTorus.selectedPotential_eq_zero,
      `JainFirst.Pairwise.NativeHeightTorus.selectedPotential_inverse_circulation_eq_zero])]
  unless owners.size == 5 do
    throwError "Native height torus audit must have exactly five implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate native height torus owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native height torus implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native height torus owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native height torus owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty native height torus actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate native height torus required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native height torus public head: {name}"
      if isPrivateName name then
        throwError m!"Native height torus required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Native height torus public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native height torus axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_HEIGHT_TORUS_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_HEIGHT_TORUS_ORIGIN {summary.compress}"
  unless seenRequired.size == 73 do
    throwError "Native height torus audit must check exactly 73 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_HEIGHT_TORUS_SUMMARY {summary.compress}"
