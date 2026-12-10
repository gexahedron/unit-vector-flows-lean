module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Selection
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Index
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Native
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Selection
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Index
import all JainFirst.Unconditional.RelativeHomotopyRegularity.Native
import Lean

/-!
Exhaustive actual-origin, exported-theorem and recursive standard-three axiom
audit. Every declaration in each implementation origin is included, including
private and generated declarations. This audit grants no geometric producer
premise and does not change any blueprint action status.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.Selection, #[
      `JainFirst.Unconditional.RelativeHomotopyRegularity.residual_positiveRegularParameters,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.dense_positiveRegularParameters,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.exists_positiveRegularParameter_mem_open,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.exists_positiveRegularParameter_mem_ball,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.identity_state_surjective_joint,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.nonnegativeRegularParameter_of_positive,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.residual_regularParameters,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.dense_regularParameters,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.exists_regularParameter_mem_open,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.exists_regularParameter_mem_ball]),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate, #[
      `JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_apply,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_fixedParameter,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_geometricDerivative,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_hasFDerivAt,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_contDiffAt,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.reassociateSection_surjective_fderiv]),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.Index, #[
      `JainFirst.Unconditional.RelativeHomotopyRegularity.geometricExtension_isFredholm,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.geometricExtension_index,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.stateIndex_lowerBound_of_geometric_surjective,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.stateIndex_ge_neg_one_of_neck_surjective,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.not_surjective_neck_of_stateIndex_le_neg_two,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.geometricDerivative_eq_coprod,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.actualGeometricDerivative_isFredholm,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.actualGeometricDerivative_index,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.actualStateIndex_lowerBound,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.differentiableAt_fixedRelativeParameter,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.relativeFamily_geometricDerivative_isFredholm,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.relativeFamily_geometricDerivative_index,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.relativeFamily_stateIndex_ge_neg_one,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.relativeFamily_negativeIndex_zeroSet_empty]),
    (`JainFirst.Unconditional.RelativeHomotopyRegularity.Native, #[
      `JainFirst.Unconditional.RelativeHomotopyRegularity.NativeRepresentation.surjective_of_positiveRegularParameter,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.native_identity_surjective,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.exists_nativeRegularParameter_mem_open,
      `JainFirst.Unconditional.RelativeHomotopyRegularity.exists_nativeRegularParameter_mem_ball])]
  unless owners.size == 4 && owners.foldl (fun n e ↦ n + e.2.size) 0 == 34 do
    throwError "Expected exactly four implementation origins and 34 public theorem heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
      ).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported public head: {name}"
      if isPrivateName name then
        throwError m!"Required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Required declaration is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("module", toJson owner.toString),
        ("name", toJson name.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"RELATIVE_HOMOTOPY_REGULARITY_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let row := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"RELATIVE_HOMOTOPY_REGULARITY_ORIGIN {row.compress}"
  unless seenRequired.size == 34 do
    throwError "Expected exactly 34 distinct public theorem heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RELATIVE_HOMOTOPY_REGULARITY_SUMMARY {summary.compress}"
