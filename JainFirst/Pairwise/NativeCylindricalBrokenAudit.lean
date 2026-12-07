module

public import JainFirst.Pairwise.NativeCylindricalBrokenNecks
public import JainFirst.Pairwise.NativeCylindricalBrokenClasses
public import JainFirst.Pairwise.NativeCylindricalBrokenNoConcentration
public import JainFirst.Pairwise.NativeCylindricalBrokenWeights
public import JainFirst.Pairwise.NativeCylindricalBrokenRetained
public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersBackground
public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersTrace
public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper
public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersRemaining
public import JainFirst.Pairwise.NativeCylindricalBrokenCharacters
public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersRetained
import all JainFirst.Pairwise.NativeCylindricalBrokenNecks
import all JainFirst.Pairwise.NativeCylindricalBrokenClasses
import all JainFirst.Pairwise.NativeCylindricalBrokenNoConcentration
import all JainFirst.Pairwise.NativeCylindricalBrokenWeights
import all JainFirst.Pairwise.NativeCylindricalBrokenRetained
import all JainFirst.Pairwise.NativeCylindricalBrokenCharactersBackground
import all JainFirst.Pairwise.NativeCylindricalBrokenCharactersTrace
import all JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper
import all JainFirst.Pairwise.NativeCylindricalBrokenCharactersRemaining
import all JainFirst.Pairwise.NativeCylindricalBrokenCharacters
import all JainFirst.Pairwise.NativeCylindricalBrokenCharactersRetained
import Lean

/-!
Exhaustive actual-origin, explicit exported-head and recursive standard-three
axiom audit of original confined cylindrical necks, integral broken-strip
classes, same-selection concentration exclusion, original quotient weights,
and the literal retained-member attachment. The original upper trace and
untouched relative characters, transported lower cylinder, one common
normalization and the named original circulation weights are included.
Every private/generated originating declaration is included.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalBrokenNecks, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.connected_neck_close,
      `JainFirst.Pairwise.NativeCylindricalBroken.selected_finite_neck_close]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenClasses, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.exists_selected_finite_class_subsequence,
      `JainFirst.Pairwise.NativeCylindricalBroken.selected_finite_polygonClass]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenNoConcentration, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.selected_profile_concentration_empty,
      `JainFirst.Pairwise.NativeCylindricalBroken.crossIncoming_profile_concentration_empty]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenWeights, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.cylindrical_selected_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalBroken.crossBlock_selected_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalBroken.crossBlock_selected_weight_product,
      `JainFirst.Pairwise.NativeCylindricalBroken.crossIncoming_two_level_quotient_weight]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenRetained, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.nativeCompactWindow,
      `JainFirst.Pairwise.NativeCylindricalBroken.isCompact_nativeCompactWindow,
      `JainFirst.Pairwise.NativeCylindricalBroken.retained_incoming_range_subset,
      `JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_polygonClass,
      `JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_two_level_weight]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenCharactersBackground, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.relativeCharacterLift,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.relativeCharacterLift_kronecker,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.relativeCharacterLift_lifts,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.backgroundBraneOfCharacter,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.backgroundBraneOfCharacter_evaluate,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalAmbient_homologyOne_zero]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenCharactersTrace, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceSphereCoordinate,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceSphereDegree,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceAmbientDegree,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceAmbientDegree_apply,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceHalfMaslov_absolute]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenCharactersUpper, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.originalFullProjection,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.originalCylinderAssembly,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.originalFullProjection_selected_false,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.originalFullProjection_selected_true,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.originalFullProjection_remaining,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonBackground,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalAmbientDegrees,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonBackground_kronecker,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperPair,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperTraceProjection,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperTraceProjection_fst,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingAssembly,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingAssembly_mem,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair_fst,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees_selected,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees_remaining,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees_absolute,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperBrane,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperBrane_evaluate]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenCharactersRemaining, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.remainingDiagonalPair,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.remainingPolePair,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair_diagonal,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair_pole,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.remainingDiagonalDegree,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.remainingPoleDegree,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair_diagonalDegree,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair_poleDegree,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees_remaining_diagonal,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees_remaining_poles]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenCharacters, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerLabel,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerPair,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerAssembly,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerAssembly_fst,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerAssembly_background,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerBrane,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerBrane_evaluate,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLabels,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonBranes,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalPolygonDegrees,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalPolygonDegrees_absolute,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalPolygonDegrees_upper_disc,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalPolygonDegrees_lower_disc,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingLabels,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingLabels_mapsTo,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingClassMap,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation_absolute,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation_disc,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation_upper_disc,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingExponent,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.circulationCharacter,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingWeight,
      `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingWeight_eq]),
    (`JainFirst.Pairwise.NativeCylindricalBrokenCharactersRetained, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_original_exponents,
      `JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_original_weights])]
  unless owners.size == 11 do
    throwError "Native cylindrical broken-strip audit must have exactly 11 implementation owners"
  let requiredDefinitions : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalBroken.nativeCompactWindow,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.relativeCharacterLift,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.backgroundBraneOfCharacter,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceSphereCoordinate,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceSphereDegree,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.traceAmbientDegree,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.originalFullProjection,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.originalCylinderAssembly,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonBackground,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalAmbientDegrees,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperPair,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperTraceProjection,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingAssembly,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.upperRemainingPair,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperDegrees,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.actualUpperBrane,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.remainingDiagonalPair,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.remainingPolePair,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.remainingDiagonalDegree,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.remainingPoleDegree,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerLabel,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerPair,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerAssembly,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLowerBrane,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonLabels,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.commonBranes,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.cylindricalPolygonDegrees,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingLabels,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingClassMap,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingExponent,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.circulationCharacter,
    `JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingWeight]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate native cylindrical broken-strip owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native cylindrical broken-strip implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native cylindrical broken-strip owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native cylindrical broken-strip owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty native cylindrical broken-strip actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate native cylindrical broken-strip required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native cylindrical broken-strip public head: {name}"
      if isPrivateName name then
        throwError m!"Native cylindrical broken-strip required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Native cylindrical broken-strip public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.defnInfo _) =>
        unless requiredDefinitions.contains name do
          throwError m!"Native cylindrical broken-strip theorem head is a definition: {name}"
      | some (.thmInfo _) =>
        if requiredDefinitions.contains name then
          throwError m!"Native cylindrical broken-strip definition head is a theorem: {name}"
      | _ => throwError m!"Native cylindrical broken-strip required-public head has the wrong kind: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native cylindrical broken-strip axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_CYLINDRICAL_BROKEN_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_CYLINDRICAL_BROKEN_ORIGIN {summary.compress}"
  unless seenRequired.size == 84 do
    throwError "Native cylindrical broken-strip audit must check exactly 84 explicit public heads"
  unless requiredDefinitions.size == 34 && requiredDefinitions.all seenRequired.contains do
    throwError "Native cylindrical broken-strip audit must check exactly 34 explicit public definitions"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_CYLINDRICAL_BROKEN_SUMMARY {summary.compress}"
