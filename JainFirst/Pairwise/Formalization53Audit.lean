module

import JainFirst.Pairwise.Formalization53
import all JainFirst.Pairwise.TrineHeightGluingNativeCurve
import all JainFirst.Pairwise.TrineHeightGluingParameterLinearizationInverse
import all JainFirst.Pairwise.TrineHeightGluingParameterLinearizationSource
import all JainFirst.Pairwise.TrineHeightGluingParameterLinearizationSymbol
import all JainFirst.Pairwise.TrineHeightGluingSmoothOffset
import all JainFirst.Pairwise.TrineHeightGluingSmoothParameterBackground
import all JainFirst.Pairwise.TrineHeightGluingSmoothParameterReadout
import all JainFirst.Pairwise.TrineHeightGluingSplicedCentral
import all JainFirst.Pairwise.TrineHeightGluingSplicedFinite
import all JainFirst.Pairwise.TrineHeightGluingSplicedProfiles
import all JainFirst.Pairwise.TrineHeightGluingSplicedSource
import all JainFirst.Pairwise.TrineKleinHilbertHeightNativeCurve
import all JainFirst.Pairwise.TrineKleinHilbertHeightSourceGluing
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActual
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActualProfiles
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyFormula
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyProfiles
import all JainFirst.Pairwise.TrineSpatialGluingGaugeFamilySource
import all JainFirst.Pairwise.TrineSpatialGluingGaugeJetFields
import all JainFirst.Pairwise.TrineSpatialGluingGaugeJetInverse
import all JainFirst.Pairwise.TrineSpatialGluingGaugeJetOperators
import all JainFirst.Pairwise.TrineSpatialGluingNativeCurve
import all JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
import all JainFirst.Pairwise.TrineSpatialGluingNativeCurveInterval
import all JainFirst.Pairwise.TrineSpatialGluingParameterLinearizationCoefficient
import all JainFirst.Pairwise.TrineSpatialGluingParameterLinearizationInverse
import all JainFirst.Pairwise.TrineSpatialGluingSmoothParameterBackground
import all JainFirst.Pairwise.TrineSpatialGluingSmoothParameterCompact
import all JainFirst.Pairwise.TrineSpatialGluingSmoothParameterReadout
import all JainFirst.Pairwise.TrineSpatialGluingSplicedAlignment
import all JainFirst.Pairwise.TrineSpatialGluingSplicedCentral
import all JainFirst.Pairwise.TrineSpatialGluingSplicedProfiles
import all JainFirst.Pairwise.TrineSpatialGluingSplicedProjection
import Lean

/-! Exhaustive audit of all new or repaired implementation origins, including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightGluingNativeCurve,
    `JainFirst.Pairwise.TrineHeightGluingParameterLinearizationInverse,
    `JainFirst.Pairwise.TrineHeightGluingParameterLinearizationSource,
    `JainFirst.Pairwise.TrineHeightGluingParameterLinearizationSymbol,
    `JainFirst.Pairwise.TrineHeightGluingSmoothOffset,
    `JainFirst.Pairwise.TrineHeightGluingSmoothParameterBackground,
    `JainFirst.Pairwise.TrineHeightGluingSmoothParameterReadout,
    `JainFirst.Pairwise.TrineHeightGluingSplicedCentral,
    `JainFirst.Pairwise.TrineHeightGluingSplicedFinite,
    `JainFirst.Pairwise.TrineHeightGluingSplicedProfiles,
    `JainFirst.Pairwise.TrineHeightGluingSplicedSource,
    `JainFirst.Pairwise.TrineKleinHilbertHeightNativeCurve,
    `JainFirst.Pairwise.TrineKleinHilbertHeightSourceGluing,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActual,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActualProfiles,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyFormula,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyProfiles,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeFamilySource,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeJetFields,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeJetInverse,
    `JainFirst.Pairwise.TrineSpatialGluingGaugeJetOperators,
    `JainFirst.Pairwise.TrineSpatialGluingNativeCurve,
    `JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit,
    `JainFirst.Pairwise.TrineSpatialGluingNativeCurveInterval,
    `JainFirst.Pairwise.TrineSpatialGluingParameterLinearizationCoefficient,
    `JainFirst.Pairwise.TrineSpatialGluingParameterLinearizationInverse,
    `JainFirst.Pairwise.TrineSpatialGluingSmoothParameterBackground,
    `JainFirst.Pairwise.TrineSpatialGluingSmoothParameterCompact,
    `JainFirst.Pairwise.TrineSpatialGluingSmoothParameterReadout,
    `JainFirst.Pairwise.TrineSpatialGluingSplicedAlignment,
    `JainFirst.Pairwise.TrineSpatialGluingSplicedCentral,
    `JainFirst.Pairwise.TrineSpatialGluingSplicedProfiles,
    `JainFirst.Pairwise.TrineSpatialGluingSplicedProjection]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Formalization 53 module was not imported: {moduleName}"
    unless names.any (fun n ↦ match env.getModuleIdxFor? n with
      | none => false
      | some idx => env.header.moduleNames[idx.toNat]!.toString == moduleName.toString) do
      throwError m!"No originating declarations in {moduleName}"
  for name in names do
    let some idx := env.getModuleIdxFor? name | throwError m!"Missing module: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"FORMALIZATION53_AXIOMS {entry.compress}"
  logInfo m!"Formalization 53 axiom audit passed for {names.size} declarations."
