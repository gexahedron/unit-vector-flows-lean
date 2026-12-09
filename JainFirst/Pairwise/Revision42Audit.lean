module

import JainFirst.Pairwise.Revision42
import all JainFirst.Floer.V4.PairExistence.IntrinsicStripComparison
import all JainFirst.Floer.V4.PairExistence.NativeStripComparison
import all JainFirst.Native.NativeKleinCayleyCompatibility
import all JainFirst.Native.NativeKleinCayleyFamily
import all JainFirst.Native.NativeKleinCayleyFields
import all JainFirst.Native.NativeKleinLocalizedFields
import all JainFirst.Native.StripCompanionSeparation
import all JainFirst.Native.StripForwardPhaseSlice
import all JainFirst.Pairwise.TrineHeightForwardIsolation
import all JainFirst.Pairwise.TrineKleinHilbertFamily
import all JainFirst.Pairwise.TrineKleinParameterDerivative
import all JainFirst.Pairwise.TrineKleinPerturbationWindow
import all JainFirst.Pairwise.TrineKleinPerturbations
import all JainFirst.Pairwise.TrineNativeCompanionSeparation
import all JainFirst.Pairwise.TrineSpatialAveragedKernel
import all JainFirst.Pairwise.TrineSpatialAveragedPhase
import all JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients
import all JainFirst.Pairwise.TrineSpatialBoundaryWeakChart
import all JainFirst.Pairwise.TrineSpatialFeatureL2
import all JainFirst.Pairwise.TrineSpatialHeightTranslationPhase
import all JainFirst.Pairwise.TrineSpatialInverseCoordinates
import all JainFirst.Pairwise.TrineSpatialNativeAmbientJets
import all JainFirst.Pairwise.TrineSpatialNativePhaseSlice
import all JainFirst.Pairwise.TrineSpatialNativeTranslationDecay
import all JainFirst.Pairwise.TrineSpatialNativeTranslationField
import all JainFirst.Pairwise.TrineSpatialNativeTranslationKernel
import all JainFirst.Pairwise.TrineSpatialNativeTranslationOrbit
import all JainFirst.Pairwise.TrineSpatialNativeTranslationReadBounds
import all JainFirst.Pairwise.TrineSpatialNativeTranslationTrace
import all JainFirst.Pairwise.TrineSpatialPointPhase
import all JainFirst.Pairwise.TrineSpatialZeroBoundary
import all JainFirst.Pairwise.TrineSpatialZeroEnergy
import all JainFirst.Pairwise.TrineSpatialZeroRegularity
import all JainFirst.Pairwise.TrineSpatialZeroRepresentation
import all JainFirst.Pairwise.TrineSpatialZeroStrip
import Lean

/-!
# Exhaustive axiom audit for the revision 42 implementation

Every declaration originating in the new implementation modules is checked,
including private helpers, definitions, fields and generated declarations.
Only the three standard classical logical axioms are allowed.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.V4.PairExistence.IntrinsicStripComparison,
    `JainFirst.Floer.V4.PairExistence.NativeStripComparison,
    `JainFirst.Native.NativeKleinCayleyCompatibility,
    `JainFirst.Native.NativeKleinCayleyFamily,
    `JainFirst.Native.NativeKleinCayleyFields,
    `JainFirst.Native.NativeKleinLocalizedFields,
    `JainFirst.Native.StripCompanionSeparation,
    `JainFirst.Native.StripForwardPhaseSlice,
    `JainFirst.Pairwise.TrineHeightForwardIsolation,
    `JainFirst.Pairwise.TrineKleinHilbertFamily,
    `JainFirst.Pairwise.TrineKleinParameterDerivative,
    `JainFirst.Pairwise.TrineKleinPerturbationWindow,
    `JainFirst.Pairwise.TrineKleinPerturbations,
    `JainFirst.Pairwise.TrineNativeCompanionSeparation,
    `JainFirst.Pairwise.TrineSpatialAveragedKernel,
    `JainFirst.Pairwise.TrineSpatialAveragedPhase,
    `JainFirst.Pairwise.TrineSpatialBoundaryChartCoefficients,
    `JainFirst.Pairwise.TrineSpatialBoundaryWeakChart,
    `JainFirst.Pairwise.TrineSpatialFeatureL2,
    `JainFirst.Pairwise.TrineSpatialHeightTranslationPhase,
    `JainFirst.Pairwise.TrineSpatialInverseCoordinates,
    `JainFirst.Pairwise.TrineSpatialNativeAmbientJets,
    `JainFirst.Pairwise.TrineSpatialNativePhaseSlice,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationDecay,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationField,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationKernel,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationOrbit,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationReadBounds,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationTrace,
    `JainFirst.Pairwise.TrineSpatialPointPhase,
    `JainFirst.Pairwise.TrineSpatialZeroBoundary,
    `JainFirst.Pairwise.TrineSpatialZeroEnergy,
    `JainFirst.Pairwise.TrineSpatialZeroRegularity,
    `JainFirst.Pairwise.TrineSpatialZeroRepresentation,
    `JainFirst.Pairwise.TrineSpatialZeroStrip]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 42 module was not imported: {moduleName}"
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
    logInfo m!"REVISION42_AXIOMS {entry.compress}"
  logInfo m!"Revision 42 axiom audit passed for {names.size} declarations."
