module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative
public import JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.Ray
public import JainFirst.Unconditional.ContinuationPhysicalPhase.Readout
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame
public import JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment
public import JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative
import all JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract
import all JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback
import all JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.Ray
import all JainFirst.Unconditional.ContinuationPhysicalPhase.Readout
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame
import all JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment
import all JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes
import Lean

/-! Native-core diagnostic subset of the exact 795a5741 full audit.
The implementation-owner, required-public-head and contract-definition inventories
are restricted to twelve actual source modules. The original checking body below
is unchanged: public export/kind/origin/full-type checks, full definition bodies,
and exhaustive actual-origin recursive Std3 checks, including private and generated
objects. This diagnostic does not establish full contribution or action acceptance. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.Ray,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.Readout,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_comparison_of_ambient, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.readout_alignment_derivative, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_alignment_of_readout_eq, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_native_longitudinal_ne_zero, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_framed_longitudinal_ne_zero, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.tendsto_isometry_apply_of_moving_test, `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.tendsto_continuousLinearMap_of_basis, `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousAt_isometry_of_moving_basis_probes, `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousOn_isometry_of_source_ball_probes, `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.HasLocalGaugeNativeC0, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeGaugeParameterInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_nativeGaugeParameterInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeGaugeParameterInclusion_base, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeGaugeParameterInclusion_gauge, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.isOpen_nativeParameterNeighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.base_mem_nativeParameterNeighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeParameterPullback_region, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeParameterPullback_continuousOn, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.HasLocalGaugeNativeC0.pullbackParameters, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_gauged_source_probe, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousOn_aligned_source_probe_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.applies, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousAt_alignment_of_local_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousOn_alignment_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.neckRayInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.Ray, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_neckRayInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.Ray, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.ClockIndependentDisplacementReadout, `JainFirst.Unconditional.ContinuationPhysicalPhase.Readout, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.clockIndependentDisplacementReadout_retracted, `JainFirst.Unconditional.ContinuationPhysicalPhase.Readout, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.clockIndependentDisplacementReadout_of_base, `JainFirst.Unconditional.ContinuationPhysicalPhase.Readout, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientLeftInverse_frame, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientLeftInverse_frame_of_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contMDiffOn_reference_covector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contMDiffOn_cutoff_reference_covector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.hasCompactSupport_cutoff_reference_covector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientVertical, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contDiffOn_referenceTubeAmbientVertical, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientVertical_apply, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientVertical_injective, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contDiffOn_reference_longitudinal, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contDiffOn_shifted_reference_longitudinal, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.norm_rotation_tangentFromModel, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelRead, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelRead_raw, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelRead_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.ambient_rotationModelComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.ambient_rotationModelComparison_of_ratio, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_interior_source_probe, `JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_small_interior_source_probes, `JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_small_transported_source_probes, `JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes, "theorem")]
  let contractDefinitions : Array Name := #[`JainFirst.Unconditional.ContinuationPhysicalPhase.HasLocalGaugeNativeC0, `JainFirst.Unconditional.ContinuationPhysicalPhase.nativeGaugeParameterInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.neckRayInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.ClockIndependentDisplacementReadout, `JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientVertical, `JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelRead, `JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelComparison]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation physical-phase contract definition is absent from required inventory: {contractName}"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate continuation-physical-phase implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-physical-phase implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-physical-phase owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-physical-phase owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-physical-phase owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationPhysicalPhase." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-physical-phase source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-physical-phase required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-physical-phase head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-physical-phase public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-physical-phase public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-physical-phase head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-physical-phase head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-physical-phase head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-physical-phase head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-physical-phase head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        -- Keep readable notation, but print every proof term and binder type.
        -- Reject any remaining finite-budget omission below.
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete continuation-physical-phase public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_PHYSICAL_PHASE_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation physical-phase contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation physical-phase contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation physical-phase contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_PHYSICAL_PHASE_CONTRACT {contractRow.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Continuation-physical-phase actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-physical-phase actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-physical-phase axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CONTINUATION_PHYSICAL_PHASE_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("required_constructors", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "constructor")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CONTINUATION_PHYSICAL_PHASE_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("required_constructors", toJson ((required.filter (fun row ↦ row.2.2 == "constructor")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_PHYSICAL_PHASE_TOTAL {summary.compress}"
