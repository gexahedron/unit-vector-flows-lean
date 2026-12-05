module

public import JainFirst.Pairwise.NativeCylindricalFactorAbsolute
public import JainFirst.Pairwise.NativeCylindricalFactorLowerTopology
public import JainFirst.Pairwise.NativeCylindricalFactorTransport
public import JainFirst.Pairwise.NativeCylindricalFactorWinding
public import JainFirst.Pairwise.NativeCylindricalFactorCoordinates
public import JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse
public import JainFirst.Pairwise.NativeCylindricalFactorTrine
public import JainFirst.Pairwise.NativeCylindricalFactorLower
public import JainFirst.Pairwise.NativeCylindricalFactorPeriods
public import JainFirst.Pairwise.NativeCylindricalFactorDiscArea
public import JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods
import all JainFirst.Pairwise.NativeCylindricalFactorAbsolute
import all JainFirst.Pairwise.NativeCylindricalFactorLowerTopology
import all JainFirst.Pairwise.NativeCylindricalFactorTransport
import all JainFirst.Pairwise.NativeCylindricalFactorWinding
import all JainFirst.Pairwise.NativeCylindricalFactorCoordinates
import all JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse
import all JainFirst.Pairwise.NativeCylindricalFactorTrine
import all JainFirst.Pairwise.NativeCylindricalFactorLower
import all JainFirst.Pairwise.NativeCylindricalFactorPeriods
import all JainFirst.Pairwise.NativeCylindricalFactorDiscArea
import all JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods
import Lean

/-!
Exhaustive actual-origin and exported-head audit of the actual moved lower
factor calibration and even physical area periods. All private/generated
declarations are recursively checked against the standard three axioms.
The strict external receipts bind source, direct imports, compiler
configuration and all five artifacts.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.Pairwise.NativeCylindricalFactor.relativeArea_absolute_agreement,
      `JainFirst.Pairwise.NativeCylindricalFactorAbsolute, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.area_eq_pi_winding_of_double_lifts,
      `JainFirst.Pairwise.NativeCylindricalFactorAbsolute, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.embeddedTrineProduct_homologyOne_two_nsmul_zero,
      `JainFirst.Pairwise.NativeCylindricalFactorLowerTopology, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.embeddedTrineProduct_relative_double_lifts,
      `JainFirst.Pairwise.NativeCylindricalFactorLowerTopology, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.factorPairIso,
      `JainFirst.Pairwise.NativeCylindricalFactorTransport, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.factorArea_transport,
      `JainFirst.Pairwise.NativeCylindricalFactorTransport, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.inverseBundleSection,
      `JainFirst.Pairwise.NativeCylindricalFactorWinding, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.continuous_inverseBundleSection,
      `JainFirst.Pairwise.NativeCylindricalFactorWinding, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.inverseBundleSection_ne_zero,
      `JainFirst.Pairwise.NativeCylindricalFactorWinding, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.inverseBundleSection_winding,
      `JainFirst.Pairwise.NativeCylindricalFactorWinding, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.compactComplexCoordinates,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinates, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.complexEdgeRegrouping,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinates, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeCoordinates,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinates, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeCoordinates_complex,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinates, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeFibreRegrouping,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinates, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeTangentRegrouping,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinates, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeTangentRegrouping_apply,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinates, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.continuous_edgeTangentRegrouping,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinates, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeDeterminantRegrouping,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinates, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeAssembly,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeAssembly_complex,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeTangentUngrouping,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeTangentUngrouping_apply,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.continuous_edgeTangentUngrouping,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.edgeInverseDeterminantFibreEquiv,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.continuous_edgeInverseDeterminantFibreEquiv,
      `JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.trineProduct_area_eq_winding,
      `JainFirst.Pairwise.NativeCylindricalFactorTrine, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.trineProduct_factorMaslovArea,
      `JainFirst.Pairwise.NativeCylindricalFactorTrine, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.compactForm_closed,
      `JainFirst.Pairwise.NativeCylindricalFactorLower, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.coordinates_form_pullback,
      `JainFirst.Pairwise.NativeCylindricalFactorLower, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.regroupedTrineProduct_area_eq_winding,
      `JainFirst.Pairwise.NativeCylindricalFactorLower, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.flowedVertexEmbedding,
      `JainFirst.Pairwise.NativeCylindricalFactorLower, false),
    (`JainFirst.Pairwise.NativeCylindricalFactor.movedLower_relative_double_lifts,
      `JainFirst.Pairwise.NativeCylindricalFactorLower, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.movedLower_form_zero,
      `JainFirst.Pairwise.NativeCylindricalFactorLower, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.movedLower_factorMaslovArea,
      `JainFirst.Pairwise.NativeCylindricalFactorLower, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.trineProduct_area_integralPeriod,
      `JainFirst.Pairwise.NativeCylindricalFactorPeriods, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.exists_even_area_character,
      `JainFirst.Pairwise.NativeCylindricalFactorPeriods, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.factor_isSmoothEmbedding_val,
      `JainFirst.Pairwise.NativeCylindricalFactorDiscArea, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.factor_disc_area_eq,
      `JainFirst.Pairwise.NativeCylindricalFactorDiscArea, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.regroupedTrineProduct_area_integralPeriod,
      `JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.movedLower_factorEvenPeriods,
      `JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods, true)]
  unless required.size == 41 do
    throwError "Cylindrical lower factor required-head count changed"
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalFactorAbsolute,
    `JainFirst.Pairwise.NativeCylindricalFactorLowerTopology,
    `JainFirst.Pairwise.NativeCylindricalFactorTransport,
    `JainFirst.Pairwise.NativeCylindricalFactorWinding,
    `JainFirst.Pairwise.NativeCylindricalFactorCoordinates,
    `JainFirst.Pairwise.NativeCylindricalFactorCoordinateInverse,
    `JainFirst.Pairwise.NativeCylindricalFactorTrine,
    `JainFirst.Pairwise.NativeCylindricalFactorLower,
    `JainFirst.Pairwise.NativeCylindricalFactorPeriods,
    `JainFirst.Pairwise.NativeCylindricalFactorDiscArea,
    `JainFirst.Pairwise.NativeCylindricalFactorLowerPeriods]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical lower factor implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical lower factor owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical lower factor owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Cylindrical lower factor actual-origin inventory is empty: {owner}"
    let ownerRequired := required.filter (fun row ↦ row.2.1 == owner)
    for (name, _, isTheorem) in ownerRequired do
      if seen.contains name then
        throwError m!"Duplicate cylindrical lower factor public head: {name}"
      seen := seen.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical lower factor public head: {name}"
      if isPrivateName name then
        throwError m!"Required cylindrical lower factor head is private: {name}"
      unless names.contains name do
        throwError m!"Required cylindrical lower factor head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) =>
        unless isTheorem do throwError m!"Required cylindrical lower factor definition is a theorem: {name}"
      | some (.defnInfo _) =>
        if isTheorem then throwError m!"Required cylindrical lower factor theorem is a definition: {name}"
      | _ => throwError m!"Unexpected cylindrical lower factor declaration kind: {name}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical lower factor axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownerRequired.any (fun row ↦ row.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_CYLINDRICAL_FACTOR_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson ownerRequired.size),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_CYLINDRICAL_FACTOR_ORIGIN {summary.compress}"
  unless seen.size == required.size do
    throwError "Cylindrical lower factor required-head inventory has an unrecognized owner"
