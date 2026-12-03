module

public import JainFirst.Pairwise.MixedStageSpatialTranslationAudit
public import JainFirst.Pairwise.MixedStageEuclideanBoundaryAudit
public import JainFirst.Pairwise.MixedStageSpatialFredholmAudit
public import JainFirst.Pairwise.MixedStageEndFrameGeometryAudit
public import JainFirst.Pairwise.MixedStageFullSectionAudit
public import JainFirst.Pairwise.MixedStageSpatialAudit
public import JainFirst.Pairwise.MixedStageSpatialCoefficientAudit
public import JainFirst.Pairwise.MixedStageRoundEndModelsAudit
public import JainFirst.Pairwise.MixedStageStationaryAudit
public import JainFirst.Pairwise.MixedStageEndDecayAcceptanceAudit
public import JainFirst.Pairwise.MixedStageEndDecayAudit
import all JainFirst.Pairwise.MixedStageAmbientTube
import all JainFirst.Pairwise.MixedStageCompatibleAxisSpan
import all JainFirst.Pairwise.MixedStageEndAmbientJets
import all JainFirst.Pairwise.MixedStageEndC1
import all JainFirst.Pairwise.MixedStageEndDecay
import all JainFirst.Pairwise.MixedStageEndDecayAcceptance
import all JainFirst.Pairwise.MixedStageEndProjectors
import all JainFirst.Pairwise.MixedStageEuclideanBoundary
import all JainFirst.Pairwise.MixedStageNativeChartTransition
import all JainFirst.Pairwise.MixedStageNonstationarySection
import all JainFirst.Pairwise.MixedStageNormalizedEndC1
import all JainFirst.Pairwise.MixedStageRotationChartTrace
import all JainFirst.Pairwise.MixedStageRotationChartTransition
import all JainFirst.Pairwise.MixedStageRotationFrameField
import all JainFirst.Pairwise.MixedStageRotationTransitionBounds
import all JainFirst.Pairwise.MixedStageRoundData
import all JainFirst.Pairwise.MixedStageRoundEndModels
import all JainFirst.Pairwise.MixedStageSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageSpatialCoefficientIdentification
import all JainFirst.Pairwise.MixedStageSpatialCoefficients
import all JainFirst.Pairwise.MixedStageSpatialEndFrame
import all JainFirst.Pairwise.MixedStageSpatialFeatureTail
import all JainFirst.Pairwise.MixedStageSpatialFredholm
import all JainFirst.Pairwise.MixedStageSpatialPlanes
import all JainFirst.Pairwise.MixedStageSpatialRoundPrincipal
import all JainFirst.Pairwise.MixedStageSpatialSection
import all JainFirst.Pairwise.MixedStageSpatialStripTube
import all JainFirst.Pairwise.MixedStageSpatialSymplecticFrame
import all JainFirst.Pairwise.MixedStageSpatialTraceSpan
import all JainFirst.Pairwise.MixedStageSpatialTranslationDecay
import all JainFirst.Pairwise.MixedStageSpatialTranslationField
import all JainFirst.Pairwise.MixedStageSpatialTranslationKernel
import all JainFirst.Pairwise.MixedStageSpatialTranslationOrbit
import all JainFirst.Pairwise.MixedStageSpatialTranslationSlice
import all JainFirst.Pairwise.MixedStageSpatialTranslationTrace
import all JainFirst.Pairwise.MixedStageSpatialTube
import all JainFirst.Pairwise.MixedStageSpatialZerothEnd
import all JainFirst.Pairwise.MixedStageStationaryCharts
import all JainFirst.Pairwise.MixedStageStationaryRegularity
import all JainFirst.Pairwise.MixedStageStationaryTube
import all JainFirst.Pairwise.MixedStageTranslationReadBounds
import Lean

/-! Check the transitive axiom footprint of every declaration in the new
native selected-height mixed-stage modules, including private helpers. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.MixedStageAmbientTube,
    `JainFirst.Pairwise.MixedStageCompatibleAxisSpan,
    `JainFirst.Pairwise.MixedStageEndAmbientJets,
    `JainFirst.Pairwise.MixedStageEndC1,
    `JainFirst.Pairwise.MixedStageEndDecay,
    `JainFirst.Pairwise.MixedStageEndDecayAcceptance,
    `JainFirst.Pairwise.MixedStageEndProjectors,
    `JainFirst.Pairwise.MixedStageEuclideanBoundary,
    `JainFirst.Pairwise.MixedStageNativeChartTransition,
    `JainFirst.Pairwise.MixedStageNonstationarySection,
    `JainFirst.Pairwise.MixedStageNormalizedEndC1,
    `JainFirst.Pairwise.MixedStageRotationChartTrace,
    `JainFirst.Pairwise.MixedStageRotationChartTransition,
    `JainFirst.Pairwise.MixedStageRotationFrameField,
    `JainFirst.Pairwise.MixedStageRotationTransitionBounds,
    `JainFirst.Pairwise.MixedStageRoundData,
    `JainFirst.Pairwise.MixedStageRoundEndModels,
    `JainFirst.Pairwise.MixedStageSpatialCoefficientDomain,
    `JainFirst.Pairwise.MixedStageSpatialCoefficientIdentification,
    `JainFirst.Pairwise.MixedStageSpatialCoefficients,
    `JainFirst.Pairwise.MixedStageSpatialEndFrame,
    `JainFirst.Pairwise.MixedStageSpatialFeatureTail,
    `JainFirst.Pairwise.MixedStageSpatialFredholm,
    `JainFirst.Pairwise.MixedStageSpatialPlanes,
    `JainFirst.Pairwise.MixedStageSpatialRoundPrincipal,
    `JainFirst.Pairwise.MixedStageSpatialSection,
    `JainFirst.Pairwise.MixedStageSpatialStripTube,
    `JainFirst.Pairwise.MixedStageSpatialSymplecticFrame,
    `JainFirst.Pairwise.MixedStageSpatialTraceSpan,
    `JainFirst.Pairwise.MixedStageSpatialTranslationDecay,
    `JainFirst.Pairwise.MixedStageSpatialTranslationField,
    `JainFirst.Pairwise.MixedStageSpatialTranslationKernel,
    `JainFirst.Pairwise.MixedStageSpatialTranslationOrbit,
    `JainFirst.Pairwise.MixedStageSpatialTranslationSlice,
    `JainFirst.Pairwise.MixedStageSpatialTranslationTrace,
    `JainFirst.Pairwise.MixedStageSpatialTube,
    `JainFirst.Pairwise.MixedStageSpatialZerothEnd,
    `JainFirst.Pairwise.MixedStageStationaryCharts,
    `JainFirst.Pairwise.MixedStageStationaryRegularity,
    `JainFirst.Pairwise.MixedStageStationaryTube,
    `JainFirst.Pairwise.MixedStageTranslationReadBounds]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for m in modules do
    unless env.header.moduleNames.contains m do
      throwError m!"Mixed-stage audit module was not imported: {m}"
  if names.isEmpty then
    throwError m!"Mixed-stage audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for a in (← collectAxioms name) do
      unless allowed.contains a do
        throwError m!"Unexpected axiom in {name}: {a}"
  logInfo m!"Native selected-height mixed-stage axiom audit passed for {names.size} declarations."
