module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest
public import JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest
import all JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice
import all JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest
import Lean

/-! Five-owner analytic diagnostic: exhaustive actual-origin and recursive Std3 audit.
The five implementation sources are exactly the revised primary 5336250 sources.
Every declaration from these origins, including private and generated declarations,
is inspected; all 31 public heads and both definition bodies are printed in full.
This bounded diagnostic does not establish the full action or integration audit. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_normalized_physical_component_test, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_scalarRawRead_covector, `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_ambientFunctional_variableFrame, `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_pulled_sourceFunctional_variableFrame, `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_pulled_literalPhaseFunctional_variableTwist, `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_sourceFunctional_positive, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_sourceFunctional_rightInverse, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.sourceFunctional_surjective, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.sourceFunctional_ne_zero, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.sourceFunctional_closed_codim_one, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.literalPhaseFunctional_nonzero_surjective, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_literalPhaseFunctional_rightInverse, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.literalPhaseFunctional_closed_codim_one, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.reference_centre_in_phaseDomain, `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.reference_physicalPhase_at_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.reference_physicalPhase_continuous_near_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.physicalPhase_pullback_of_reference_tube, `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.isOpen_componentPhaseWindow, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow_subset_openStrip, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow_negative_plateau, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow_positive_plateau, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_nonstationary_component_phase_window, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_normalized_shifted_reference_component_test, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referencePhaseCovector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referencePhaseCovector_apply, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.tsupport_referencePhaseCovector_subset, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.hasCompactSupport_referencePhaseCovector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contMDiffOn_referencePhaseCovector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_smooth_normalized_shifted_reference_component_test, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_normalized_componentPhaseTest, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest, "theorem")]
  unless owners.size == 5 && required.size == 31 do
    throwError "Continuation physical-phase implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[`JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow, `JainFirst.Unconditional.ContinuationPhysicalPhase.referencePhaseCovector]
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
