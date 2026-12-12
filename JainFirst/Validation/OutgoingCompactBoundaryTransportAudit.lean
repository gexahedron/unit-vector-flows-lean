module

public import JainFirst.Validation.OutgoingCompactBoundaryTransport
import all JainFirst.Validation.OutgoingCompactBoundaryTransport
import Lean

/-! Exhaustive actual-origin audit for the ordered physical boundary pair.
No compact gluing, strip/count transport or blueprint promotion is asserted. -/

open Lean Elab Command

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Validation.OutgoingCompactBoundaryTransport
  let required : Array (Name × String) := #[
    (`JainFirst.Pairwise.outgoingCompactBoundaryTransport, "definition"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryTransport_zero, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryTransport_one, "theorem"),
    (`JainFirst.Pairwise.continuous_outgoingCompactBoundaryTransport, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryPath, "definition"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryPath_apply, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryTransport_ordered_support, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryTransport_ordered_support_of_sameHamiltonian, "theorem"),
    (`JainFirst.Pairwise.outgoingPairUpdate, "definition"),
    (`JainFirst.Pairwise.nativeEndPairRead_outgoingPairUpdate, "theorem"),
    (`JainFirst.Pairwise.outgoingPairUpdate_comp, "theorem"),
    (`JainFirst.Pairwise.contMDiff_outgoingPairUpdate, "theorem"),
    (`JainFirst.Pairwise.outgoingPairRaw, "definition"),
    (`JainFirst.Pairwise.outgoingPairRawInv, "definition"),
    (`JainFirst.Pairwise.contMDiff_outgoingPairRaw, "theorem"),
    (`JainFirst.Pairwise.contMDiff_outgoingPairRawInv, "theorem"),
    (`JainFirst.Pairwise.outgoingPairRawInv_raw, "theorem"),
    (`JainFirst.Pairwise.outgoingPairRaw_rawInv, "theorem"),
    (`JainFirst.Pairwise.outgoingPairUpdate_raw_eq_native, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryRaw, "definition"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryRawInv, "definition"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryRaw_eq, "theorem"),
    (`JainFirst.Pairwise.contMDiff_outgoingCompactBoundaryRaw, "theorem"),
    (`JainFirst.Pairwise.contMDiff_outgoingCompactBoundaryRawInv, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryRawInv_raw, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryRaw_rawInv, "theorem"),
    (`JainFirst.Pairwise.mfderiv_signedEdgeFlow_comp, "theorem"),
    (`JainFirst.Pairwise.outgoingPairGenerator, "definition"),
    (`JainFirst.Pairwise.contMDiff_outgoingPairGenerator, "theorem"),
    (`JainFirst.Pairwise.outgoingPairRaw_generator, "theorem"),
    (`JainFirst.Pairwise.outgoingPairRaw_mpullback, "theorem"),
    (`JainFirst.Pairwise.outgoingPairUpdate_raw_mpullback, "theorem"),
    (`JainFirst.Pairwise.outgoingEdgeGenerator, "definition"),
    (`JainFirst.Pairwise.contMDiff_outgoingEdgeGenerator, "theorem"),
    (`JainFirst.Pairwise.outgoingPhysicalHamiltonian, "definition"),
    (`JainFirst.Pairwise.contMDiff_outgoingPhysicalHamiltonian, "theorem"),
    (`JainFirst.Pairwise.outgoingFinalHamiltonian, "definition"),
    (`JainFirst.Pairwise.contMDiff_outgoingFinalHamiltonian, "theorem"),
    (`JainFirst.Pairwise.coordinates_outgoingPairUpdate, "theorem"),
    (`JainFirst.Pairwise.outgoingPairUpdate_raw_generator, "theorem"),
    (`JainFirst.Pairwise.outgoingEdgeDiffeomorph, "definition"),
    (`JainFirst.Pairwise.outgoingPhysicalHamiltonian_curve_defect, "theorem"),
    (`JainFirst.Pairwise.outgoingFinalHamiltonian_curve_derivative_iff, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryInversePath, "definition"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryPathEquiv, "definition"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryPath_smooth, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryInversePath_smooth, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryPath_smooth_iff, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactBoundaryPath_equation_iff, "theorem"),
    (`JainFirst.Pairwise.OutgoingCompactTransportedChord, "definition"),
    (`JainFirst.Pairwise.outgoingCompactTransportedChordEquiv, "definition"),
    (`JainFirst.Pairwise.outgoingClockMap, "definition"),
    (`JainFirst.Pairwise.outgoingClockTime, "definition"),
    (`JainFirst.Pairwise.outgoingClockOldLabel, "definition"),
    (`JainFirst.Pairwise.outgoingClockNewLabel, "definition"),
    (`JainFirst.Pairwise.outgoingClockMap_mapsTo, "theorem"),
    (`JainFirst.Pairwise.outgoingClock_disc_character, "theorem"),
    (`JainFirst.Pairwise.outgoingCompactDegreeDifference, "definition"),
    (`JainFirst.Pairwise.exists_outgoingCompactOriginalEndpointGauge, "theorem"),
    (`JainFirst.Pairwise.selectedOutgoingCompactBoundarySupport, "theorem")]
  let guarded : Array Name := #[
    `JainFirst.Pairwise.outgoingCompactBoundaryTransport_ordered_support,
    `JainFirst.Pairwise.outgoingCompactBoundaryTransport_ordered_support_of_sameHamiltonian,
    `JainFirst.Pairwise.outgoingFinalHamiltonian_curve_derivative_iff,
    `JainFirst.Pairwise.outgoingCompactTransportedChordEquiv,
    `JainFirst.Pairwise.outgoingClock_disc_character,
    `JainFirst.Pairwise.exists_outgoingCompactOriginalEndpointGauge,
    `JainFirst.Pairwise.selectedOutgoingCompactBoundarySupport]
  let expected : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless fullEnv.header.moduleNames.contains owner do
    throwError m!"Missing actual #351 proof origin: {owner}"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "The exact #351 module requires direct public and import-all access"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let names := (fullEnv.constants.fold (init := #[]) fun names name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => names
    | some i =>
      if fullEnv.header.moduleNames[i.toNat]! == owner then names.push name else names
    ).qsort Name.quickLt
  unless required.size == 60 && guarded.size == 7 && !names.isEmpty do
    throwError "Wrong #351 declaration inventory size"
  let mut seen : Array Name := #[]
  for (name, kind) in required do
    unless names.contains name && publicEnv.contains name && !isPrivateName name &&
        !seen.contains name do
      throwError m!"Missing, wrong origin, private or duplicate required declaration {name}"
    seen := seen.push name
    let info := (fullEnv.find? name).get!
    unless kindOf info == kind && !info.type.hasMVar && !info.type.hasFVar &&
        !info.type.hasLooseBVars do
      throwError m!"Wrong kind or open type for {name}"
    if guarded.contains name then
      let rendered ← liftTermElabM do
        withOptions (fun o ↦ ((o.setBool `pp.deepTerms true).setBool
          `pp.funBinderTypes true).set `pp.maxSteps (1000000 : Nat)) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if rendered.contains '⋯' then
        throwError m!"Incomplete contract printout: {name}"
      logInfo m!"OUTGOING_351_CONTRACT {name} {rendered}"
  let mut union : Array Name := #[]
  for name in names do
    let info := (fullEnv.find? name).get!
    if kindOf info == "axiom" || info.type.hasMVar || info.type.hasFVar ||
        info.type.hasLooseBVars do
      throwError m!"Axiom or open elaborated type in actual origin: {name}"
    let axes ← collectAxioms name
    unless axes.all (fun a ↦ expected.contains a) do
      throwError m!"Nonstandard recursive axiom in actual origin: {name}: {axes}"
    if guarded.contains name then
      unless axes.size == expected.size && expected.all (fun a ↦ axes.contains a) do
        throwError m!"Literal Std3 guard mismatch: {name}"
    for a in axes do
      unless union.contains a do union := union.push a
    logInfo m!"OUTGOING_351_ORIGIN {name} kind={kindOf info} private={isPrivateName name} exported={publicEnv.contains name} axioms={axes}"
  unless union.size == expected.size && expected.all (fun a ↦ union.contains a) do
    throwError "Wrong recursive axiom union"
  logInfo m!"OUTGOING_351_AUDIT_PASS required={required.size} actual={names.size} private={(names.filter isPrivateName).size} guards={guarded.size}"
