module

import JainFirst.Pairwise.Formalization52
import all JainFirst.Pairwise.TrineHeightGluingNativeFinite
import all JainFirst.Pairwise.TrineHeightGluingNativeIndex
import all JainFirst.Pairwise.TrineHeightGluingParameterBackground
import all JainFirst.Pairwise.TrineHeightGluingParameterOffset
import all JainFirst.Pairwise.TrineHeightGluingParameterReadout
import all JainFirst.Pairwise.TrineHeightGluingProperness
import all JainFirst.Pairwise.TrineHeightGluingPropernessFinite
import all JainFirst.Pairwise.TrineHeightGluingSeparation
import all JainFirst.Pairwise.TrineKleinHilbertHeightNativeGluing
import all JainFirst.Pairwise.TrineSpatialGluingNativeIndex
import all JainFirst.Pairwise.TrineSpatialGluingNativeIndexPhase
import all JainFirst.Pairwise.TrineSpatialGluingNativeIndexQuotient
import all JainFirst.Pairwise.TrineSpatialGluingNativeIndexSlice
import all JainFirst.Pairwise.TrineSpatialGluingParameterBackground
import all JainFirst.Pairwise.TrineSpatialGluingParameterCoefficients
import all JainFirst.Pairwise.TrineSpatialGluingParameterJets
import all JainFirst.Pairwise.TrineSpatialGluingParameterOffset
import all JainFirst.Pairwise.TrineSpatialGluingParameterReadout
import all JainFirst.Pairwise.TrineSpatialGluingProjectionGauge
import all JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeActual
import all JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeNeighborhood
import all JainFirst.Pairwise.TrineSpatialGluingProjectionGaugePlanes
import all JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeSource
import all JainFirst.Pairwise.TrineSpatialGluingProperness
import all JainFirst.Pairwise.TrineSpatialGluingPropernessQuotient
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjection
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJetTranslated
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets
import all JainFirst.Pairwise.TrineSpatialGluingTraceProjectionTranslated
import Lean

/-! Exhaustive audit of all new or repaired implementation origins, including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineHeightGluingNativeFinite,
    `JainFirst.Pairwise.TrineHeightGluingNativeIndex,
    `JainFirst.Pairwise.TrineHeightGluingParameterBackground,
    `JainFirst.Pairwise.TrineHeightGluingParameterOffset,
    `JainFirst.Pairwise.TrineHeightGluingParameterReadout,
    `JainFirst.Pairwise.TrineHeightGluingProperness,
    `JainFirst.Pairwise.TrineHeightGluingPropernessFinite,
    `JainFirst.Pairwise.TrineHeightGluingSeparation,
    `JainFirst.Pairwise.TrineKleinHilbertHeightNativeGluing,
    `JainFirst.Pairwise.TrineSpatialGluingNativeIndex,
    `JainFirst.Pairwise.TrineSpatialGluingNativeIndexPhase,
    `JainFirst.Pairwise.TrineSpatialGluingNativeIndexQuotient,
    `JainFirst.Pairwise.TrineSpatialGluingNativeIndexSlice,
    `JainFirst.Pairwise.TrineSpatialGluingParameterBackground,
    `JainFirst.Pairwise.TrineSpatialGluingParameterCoefficients,
    `JainFirst.Pairwise.TrineSpatialGluingParameterJets,
    `JainFirst.Pairwise.TrineSpatialGluingParameterOffset,
    `JainFirst.Pairwise.TrineSpatialGluingParameterReadout,
    `JainFirst.Pairwise.TrineSpatialGluingProjectionGauge,
    `JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeActual,
    `JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeNeighborhood,
    `JainFirst.Pairwise.TrineSpatialGluingProjectionGaugePlanes,
    `JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeSource,
    `JainFirst.Pairwise.TrineSpatialGluingProperness,
    `JainFirst.Pairwise.TrineSpatialGluingPropernessQuotient,
    `JainFirst.Pairwise.TrineSpatialGluingTraceProjection,
    `JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJetTranslated,
    `JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets,
    `JainFirst.Pairwise.TrineSpatialGluingTraceProjectionTranslated]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Formalization 52 module was not imported: {moduleName}"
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
    logInfo m!"FORMALIZATION52_AXIOMS {entry.compress}"
  logInfo m!"Formalization 52 axiom audit passed for {names.size} declarations."
