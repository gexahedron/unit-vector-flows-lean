module

import JainFirst.Pairwise.Formalization51
import all JainFirst.Floer.V4.PairExistence.SpatialStripRadialHomotopy
import all JainFirst.Pairwise.NativeCylindricalEndPlateaux
import all JainFirst.Pairwise.NativeCylindricalEndReferenceData
import all JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences
import all JainFirst.Pairwise.NativeCylindricalSelectedSplitData
import all JainFirst.Pairwise.NativeCylindricalSplitCompact
import all JainFirst.Pairwise.NativeCylindricalSplitData
import all JainFirst.Pairwise.NativeCylindricalSplitProjection
import all JainFirst.Pairwise.TrineHeightFiniteDifferentialConvention
import all JainFirst.Pairwise.TrineHeightGluingClass
import all JainFirst.Pairwise.TrineHeightGluingClassNative
import all JainFirst.Pairwise.TrineHeightGluingClassQuotient
import all JainFirst.Pairwise.TrineHeightGluingConvergence
import all JainFirst.Pairwise.TrineHeightGluingFiniteClass
import all JainFirst.Pairwise.TrineHeightGluingFiniteFamily
import all JainFirst.Pairwise.TrineHeightGluingFiniteRegular
import all JainFirst.Pairwise.TrineHeightGluingHomotopy
import all JainFirst.Pairwise.TrineHeightGluingNonstationary
import all JainFirst.Pairwise.TrineHeightGluingRegular
import all JainFirst.Pairwise.TrineHeightGluingSliceRegularity
import all JainFirst.Pairwise.TrineKleinHilbertHeightUniformGluing
import all JainFirst.Pairwise.TrineSpatialGluingClass
import all JainFirst.Pairwise.TrineSpatialGluingClassClocks
import all JainFirst.Pairwise.TrineSpatialGluingConvergence
import all JainFirst.Pairwise.TrineSpatialGluingNeckControl
import all JainFirst.Pairwise.TrineSpatialGluingRegular
import all JainFirst.Pairwise.TrineSpatialGluingSmoothInverse
import Lean

/-! Exhaustive audit of all new or repaired implementation origins, including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.V4.PairExistence.SpatialStripRadialHomotopy,
    `JainFirst.Pairwise.NativeCylindricalEndPlateaux,
    `JainFirst.Pairwise.NativeCylindricalEndReferenceData,
    `JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences,
    `JainFirst.Pairwise.NativeCylindricalSelectedSplitData,
    `JainFirst.Pairwise.NativeCylindricalSplitCompact,
    `JainFirst.Pairwise.NativeCylindricalSplitData,
    `JainFirst.Pairwise.NativeCylindricalSplitProjection,
    `JainFirst.Pairwise.TrineHeightFiniteDifferentialConvention,
    `JainFirst.Pairwise.TrineHeightGluingClass,
    `JainFirst.Pairwise.TrineHeightGluingClassNative,
    `JainFirst.Pairwise.TrineHeightGluingClassQuotient,
    `JainFirst.Pairwise.TrineHeightGluingConvergence,
    `JainFirst.Pairwise.TrineHeightGluingFiniteClass,
    `JainFirst.Pairwise.TrineHeightGluingFiniteFamily,
    `JainFirst.Pairwise.TrineHeightGluingFiniteRegular,
    `JainFirst.Pairwise.TrineHeightGluingHomotopy,
    `JainFirst.Pairwise.TrineHeightGluingNonstationary,
    `JainFirst.Pairwise.TrineHeightGluingRegular,
    `JainFirst.Pairwise.TrineHeightGluingSliceRegularity,
    `JainFirst.Pairwise.TrineKleinHilbertHeightUniformGluing,
    `JainFirst.Pairwise.TrineSpatialGluingClass,
    `JainFirst.Pairwise.TrineSpatialGluingClassClocks,
    `JainFirst.Pairwise.TrineSpatialGluingConvergence,
    `JainFirst.Pairwise.TrineSpatialGluingNeckControl,
    `JainFirst.Pairwise.TrineSpatialGluingRegular,
    `JainFirst.Pairwise.TrineSpatialGluingSmoothInverse]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Formalization 51 module was not imported: {moduleName}"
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
    logInfo m!"FORMALIZATION51_AXIOMS {entry.compress}"
  logInfo m!"Formalization 51 axiom audit passed for {names.size} declarations."
