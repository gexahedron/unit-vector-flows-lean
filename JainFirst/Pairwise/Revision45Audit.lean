module

import JainFirst.Pairwise.Revision45
import all JainFirst.Floer.RoundDiscProductTrineEquatorEndpoint
import all JainFirst.Floer.RoundDiscProductTrineEquatorEndpointAcceptance
import all JainFirst.Floer.RoundDiscProductTrineEquatorVariation
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscBoundaryFrame
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeVariation
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscPhysicalCartesian
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscReturnNative
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFields
import all JainFirst.Pairwise.FiniteStageCountEndpoint
import all JainFirst.Pairwise.GenericFiniteEndpoint
import all JainFirst.Pairwise.GraphNativeFiniteCount
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundProfile
import all JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSignedIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionPackage
import all JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndex
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Pairwise.NativeHeightFiniteSymmetry
import all JainFirst.Pairwise.NativeHeightFiniteVertex
import all JainFirst.Pairwise.TrineHeightFamilyIsolatedEnergy
import all JainFirst.Pairwise.TrineHeightFamilyParity
import all JainFirst.Pairwise.TrineKleinHilbertHeightFamily
import all JainFirst.Pairwise.TrineKleinHilbertHeightFiniteVertex
import all JainFirst.Pairwise.TrineKleinHilbertHeightJointCenter
import all JainFirst.Pairwise.TrineKleinHilbertHeightParity
import all JainFirst.Pairwise.TrineKleinHilbertHeightRegularData
import all JainFirst.Pairwise.TrineKleinHilbertHeightRegularSelection
import all JainFirst.Pairwise.TrineKleinHilbertHeightStationary
import all JainFirst.Pairwise.TrineSpatialHeightFamilyFredholm
import all JainFirst.Pairwise.TrineSpatialHeightFamilyIndex
import all JainFirst.Pairwise.TrineSpatialHeightFamilyWeight
import all JainFirst.Pairwise.TrineSpatialIsolatedIndex
import Lean

/-! Exhaustive audit of revision-45 changed implementation modules, including retained upstream additions and private/generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.RoundDiscProductTrineEquatorEndpoint,
    `JainFirst.Floer.RoundDiscProductTrineEquatorEndpointAcceptance,
    `JainFirst.Floer.RoundDiscProductTrineEquatorVariation,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscBoundaryFrame,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedTube,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeVariation,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscPhysicalCartesian,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscReturnNative,
    `JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFields,
    `JainFirst.Pairwise.FiniteStageCountEndpoint,
    `JainFirst.Pairwise.GenericFiniteEndpoint,
    `JainFirst.Pairwise.GraphNativeFiniteCount,
    `JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndex,
    `JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundProfile,
    `JainFirst.Pairwise.MixedStageCobordismRelativeNativeRoundSignedIndex,
    `JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionPackage,
    `JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndex,
    `JainFirst.Pairwise.NativeCylindricalEndsLagrangian,
    `JainFirst.Pairwise.NativeCylindricalEndsSpectral,
    `JainFirst.Pairwise.NativeHeightFiniteSymmetry,
    `JainFirst.Pairwise.NativeHeightFiniteVertex,
    `JainFirst.Pairwise.TrineHeightFamilyIsolatedEnergy,
    `JainFirst.Pairwise.TrineHeightFamilyParity,
    `JainFirst.Pairwise.TrineKleinHilbertHeightFamily,
    `JainFirst.Pairwise.TrineKleinHilbertHeightFiniteVertex,
    `JainFirst.Pairwise.TrineKleinHilbertHeightJointCenter,
    `JainFirst.Pairwise.TrineKleinHilbertHeightParity,
    `JainFirst.Pairwise.TrineKleinHilbertHeightRegularData,
    `JainFirst.Pairwise.TrineKleinHilbertHeightRegularSelection,
    `JainFirst.Pairwise.TrineKleinHilbertHeightStationary,
    `JainFirst.Pairwise.TrineSpatialHeightFamilyFredholm,
    `JainFirst.Pairwise.TrineSpatialHeightFamilyIndex,
    `JainFirst.Pairwise.TrineSpatialHeightFamilyWeight,
    `JainFirst.Pairwise.TrineSpatialIsolatedIndex]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 45 module was not imported: {moduleName}"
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
    logInfo m!"REVISION45_AXIOMS {entry.compress}"
  logInfo m!"Revision 45 axiom audit passed for {names.size} declarations."
