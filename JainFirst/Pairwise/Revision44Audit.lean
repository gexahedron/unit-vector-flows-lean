module

import JainFirst.Pairwise.Revision44
import all JainFirst.Floer.V4.PairExistence.SpatialStripCompanionSurjectivity
import all JainFirst.Floer.V4.PairExistence.SpatialStripLinearizationCongr
import all JainFirst.Native.SpatialRelativeWeakEquation
import all JainFirst.Pairwise.FiniteVertexLaurentCancellation
import all JainFirst.Pairwise.NativeHeightFiniteLaurentCount
import all JainFirst.Pairwise.TrineHeightFrozenEndGraphs
import all JainFirst.Pairwise.TrineHeightIsolatedEnergy
import all JainFirst.Pairwise.TrineHeightOffCenterEnergy
import all JainFirst.Pairwise.TrineHeightWeightedCarrier
import all JainFirst.Pairwise.TrineKleinHilbertActionSupport
import all JainFirst.Pairwise.TrineKleinHilbertJointCenter
import all JainFirst.Pairwise.TrineKleinHilbertPhysicalSection
import all JainFirst.Pairwise.TrineKleinHilbertUniversalAtCenter
import all JainFirst.Pairwise.TrinePhysicalWeightedCarrier
import all JainFirst.Pairwise.TrineRelativeChordStratum
import all JainFirst.Pairwise.TrineRelativeJointCenter
import all JainFirst.Pairwise.TrineRelativeRegularSelection
import all JainFirst.Pairwise.TrineSpatialAmbientJetBound
import all JainFirst.Pairwise.TrineSpatialCenteredRegularity
import all JainFirst.Pairwise.TrineSpatialCoordinateJets
import all JainFirst.Pairwise.TrineSpatialDerivativeUniqueness
import all JainFirst.Pairwise.TrineSpatialFrameChange
import all JainFirst.Pairwise.TrineSpatialFrameJetBound
import all JainFirst.Pairwise.TrineSpatialFrameTrace
import all JainFirst.Pairwise.TrineSpatialFredholmCenter
import all JainFirst.Pairwise.TrineSpatialFrozenWindow
import all JainFirst.Pairwise.TrineSpatialIsolatedIndex
import all JainFirst.Pairwise.TrineSpatialOffCenterFrameJetIdentity
import all JainFirst.Pairwise.TrineSpatialOffCenterFrameMaps
import all JainFirst.Pairwise.TrineSpatialOffCenterRegularity
import all JainFirst.Pairwise.TrineSpatialReverseTrace
import all JainFirst.Pairwise.TrineSpatialUniformRelativeIndex
import all JainFirst.Pairwise.TrineSpatialWeightedCoverage
import all JainFirst.Pairwise.TrineSpatialWeightedReadout
import Lean

/-! Exhaustive origin-module audit, including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.V4.PairExistence.SpatialStripCompanionSurjectivity,
    `JainFirst.Floer.V4.PairExistence.SpatialStripLinearizationCongr,
    `JainFirst.Native.SpatialRelativeWeakEquation,
    `JainFirst.Pairwise.FiniteVertexLaurentCancellation,
    `JainFirst.Pairwise.NativeHeightFiniteLaurentCount,
    `JainFirst.Pairwise.TrineHeightFrozenEndGraphs,
    `JainFirst.Pairwise.TrineHeightIsolatedEnergy,
    `JainFirst.Pairwise.TrineHeightOffCenterEnergy,
    `JainFirst.Pairwise.TrineHeightWeightedCarrier,
    `JainFirst.Pairwise.TrineKleinHilbertActionSupport,
    `JainFirst.Pairwise.TrineKleinHilbertJointCenter,
    `JainFirst.Pairwise.TrineKleinHilbertPhysicalSection,
    `JainFirst.Pairwise.TrineKleinHilbertUniversalAtCenter,
    `JainFirst.Pairwise.TrinePhysicalWeightedCarrier,
    `JainFirst.Pairwise.TrineRelativeChordStratum,
    `JainFirst.Pairwise.TrineRelativeJointCenter,
    `JainFirst.Pairwise.TrineRelativeRegularSelection,
    `JainFirst.Pairwise.TrineSpatialAmbientJetBound,
    `JainFirst.Pairwise.TrineSpatialCenteredRegularity,
    `JainFirst.Pairwise.TrineSpatialCoordinateJets,
    `JainFirst.Pairwise.TrineSpatialDerivativeUniqueness,
    `JainFirst.Pairwise.TrineSpatialFrameChange,
    `JainFirst.Pairwise.TrineSpatialFrameJetBound,
    `JainFirst.Pairwise.TrineSpatialFrameTrace,
    `JainFirst.Pairwise.TrineSpatialFredholmCenter,
    `JainFirst.Pairwise.TrineSpatialFrozenWindow,
    `JainFirst.Pairwise.TrineSpatialIsolatedIndex,
    `JainFirst.Pairwise.TrineSpatialOffCenterFrameJetIdentity,
    `JainFirst.Pairwise.TrineSpatialOffCenterFrameMaps,
    `JainFirst.Pairwise.TrineSpatialOffCenterRegularity,
    `JainFirst.Pairwise.TrineSpatialReverseTrace,
    `JainFirst.Pairwise.TrineSpatialUniformRelativeIndex,
    `JainFirst.Pairwise.TrineSpatialWeightedCoverage,
    `JainFirst.Pairwise.TrineSpatialWeightedReadout]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 44 module was not imported: {moduleName}"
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
    logInfo m!"REVISION44_AXIOMS {entry.compress}"
  logInfo m!"Revision 44 axiom audit passed for {names.size} declarations."
