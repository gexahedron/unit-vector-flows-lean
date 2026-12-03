module

import JainFirst.Pairwise.Formalization47
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedBoundary
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedReadouts
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedSection
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseDerivative
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice
import all JainFirst.Native.RelativeAreaFiniteSum
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelAtVisit
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelAttachment
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelSpan
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelTests
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteLpDerivative
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteResidual
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteVariation
import all JainFirst.Pairwise.CobordismFixedBoundarySupportedLpDerivative
import all JainFirst.Pairwise.CobordismFixedBoundarySupportedResidual
import all JainFirst.Pairwise.CobordismFixedBoundarySupportedWindow
import all JainFirst.Pairwise.NativeCylindricalTestConfiguration
import all JainFirst.Pairwise.NativeCylindricalTestProfiles
import all JainFirst.Pairwise.NativeStageActualArea
import all JainFirst.Pairwise.NativeStageAreaSupport
import all JainFirst.Pairwise.NativeStageClosedArea
import all JainFirst.Pairwise.NativeStageDegreeArea
import all JainFirst.Pairwise.TrineHeightChainEnergy
import all JainFirst.Pairwise.TrineHeightChainIndex
import all JainFirst.Pairwise.TrineHeightChainLength
import all JainFirst.Pairwise.TrineHeightCoherentIndexPhase
import all JainFirst.Pairwise.TrineHeightIndexOneConvergence
import all JainFirst.Pairwise.TrineHeightIndexOneFiniteness
import all JainFirst.Pairwise.TrineHeightSelectedChainLength
import all JainFirst.Pairwise.TrineHeightSelectedProfileIndices
import all JainFirst.Pairwise.TrineHeightSignedIndexAdditivity
import all JainFirst.Pairwise.TrineHeightSubdiscCompactness
import all JainFirst.Pairwise.TrineKleinHilbertHeightSubdiscFinite
import all JainFirst.Pairwise.TrineNativeThomChainClass
import all JainFirst.Pairwise.TrineSpatialCappedPhaseClass
import all JainFirst.Pairwise.TrineSpatialChordDeterminantSection
import all JainFirst.Pairwise.TrineSpatialChordEndNormalization
import all JainFirst.Pairwise.TrineSpatialCoherentCappedPhase
import all JainFirst.Pairwise.TrineSpatialCoherentPhaseAngle
import all JainFirst.Pairwise.TrineSpatialGeometricChainWinding
import all JainFirst.Pairwise.TrineSpatialGeometricIndexCoherence
import all JainFirst.Pairwise.TrineSpatialGeometricIndexData
import all JainFirst.Pairwise.TrineSpatialHeightDeterminantReadout
import all JainFirst.Pairwise.TrineSpatialPrescribedEndFactors
import all JainFirst.Pairwise.TrineSpatialRoundFrameBoundaryPhase
import all JainFirst.Pairwise.TrineSpatialRoundPhasePrism
import all JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction
import Lean

/-! Exhaustive origin-module audit of new and integrated implementations, including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedBoundary,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedReadouts,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedSection,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseDerivative,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice,
    `JainFirst.Native.RelativeAreaFiniteSum,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelAtVisit,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelAttachment,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelSpan,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelTests,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteLpDerivative,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteResidual,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteVariation,
    `JainFirst.Pairwise.CobordismFixedBoundarySupportedLpDerivative,
    `JainFirst.Pairwise.CobordismFixedBoundarySupportedResidual,
    `JainFirst.Pairwise.CobordismFixedBoundarySupportedWindow,
    `JainFirst.Pairwise.NativeCylindricalTestConfiguration,
    `JainFirst.Pairwise.NativeCylindricalTestProfiles,
    `JainFirst.Pairwise.NativeStageActualArea,
    `JainFirst.Pairwise.NativeStageAreaSupport,
    `JainFirst.Pairwise.NativeStageClosedArea,
    `JainFirst.Pairwise.NativeStageDegreeArea,
    `JainFirst.Pairwise.TrineHeightChainEnergy,
    `JainFirst.Pairwise.TrineHeightChainIndex,
    `JainFirst.Pairwise.TrineHeightChainLength,
    `JainFirst.Pairwise.TrineHeightCoherentIndexPhase,
    `JainFirst.Pairwise.TrineHeightIndexOneConvergence,
    `JainFirst.Pairwise.TrineHeightIndexOneFiniteness,
    `JainFirst.Pairwise.TrineHeightSelectedChainLength,
    `JainFirst.Pairwise.TrineHeightSelectedProfileIndices,
    `JainFirst.Pairwise.TrineHeightSignedIndexAdditivity,
    `JainFirst.Pairwise.TrineHeightSubdiscCompactness,
    `JainFirst.Pairwise.TrineKleinHilbertHeightSubdiscFinite,
    `JainFirst.Pairwise.TrineNativeThomChainClass,
    `JainFirst.Pairwise.TrineSpatialCappedPhaseClass,
    `JainFirst.Pairwise.TrineSpatialChordDeterminantSection,
    `JainFirst.Pairwise.TrineSpatialChordEndNormalization,
    `JainFirst.Pairwise.TrineSpatialCoherentCappedPhase,
    `JainFirst.Pairwise.TrineSpatialCoherentPhaseAngle,
    `JainFirst.Pairwise.TrineSpatialGeometricChainWinding,
    `JainFirst.Pairwise.TrineSpatialGeometricIndexCoherence,
    `JainFirst.Pairwise.TrineSpatialGeometricIndexData,
    `JainFirst.Pairwise.TrineSpatialHeightDeterminantReadout,
    `JainFirst.Pairwise.TrineSpatialPrescribedEndFactors,
    `JainFirst.Pairwise.TrineSpatialRoundFrameBoundaryPhase,
    `JainFirst.Pairwise.TrineSpatialRoundPhasePrism,
    `JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Formalization 47 module was not imported: {moduleName}"
    unless names.any (fun n ↦ match env.getModuleIdxFor? n with
      | none => false
      | some idx => env.header.moduleNames[idx.toNat]! == moduleName) do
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
    logInfo m!"FORMALIZATION47_AXIOMS {entry.compress}"
  logInfo m!"Formalization 47 axiom audit passed for {names.size} declarations."

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actual_signedIndex_additivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actual_signedIndex_additivity

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_compactness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_subdisc_compactness

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_subdisc_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_subdisc_finite

/-- info: 'JainFirst.Pairwise.TrineAmbient.prescribedHeight_stripChain_length_le_three_of_energy_lt_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.prescribedHeight_stripChain_length_le_three_of_energy_lt_two_pi

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineStripChordDeterminantSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineStripChordDeterminantSection
