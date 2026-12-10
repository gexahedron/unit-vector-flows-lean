module

public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract
import all JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry
import all JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
import all JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract
import Lean

/-! Exhaustive actual-origin audit of the original moving-track coefficient-label
attachment. The Geometry and NativeView implementations and the OriginalContract
consumer are checked as three explicit origins. Existing Paper wrappers remain
unchanged reference-only sources; no fresh acceptance of their puncture-removal
dependency cone is asserted. Every actual-origin declaration, including private
and compiler-generated declarations, has its complete type and recursive axioms
reported. All required public types and coefficient-view definition bodies are
printed in full. Only propext, Classical.choice and Quot.sound are allowed.

This audit checks elaborated code; independent original-contract and executable
evidence review are still required before the blueprint action can change. -/

open Lean Elab Command

set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.originalCylinderAssembly_readback, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.movingCoefficientHeightImage, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "definition"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.originalMovedLower_eq_coefficientHeightImage, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.movingCoefficientLower, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "definition"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.movingCoefficientLower_eq_preimage, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.physicalProfile_subset_movingCoefficientLower, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.isClosed_movingCoefficientLower, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.selectedTrack_subset_movingCoefficientLower, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.originalTrack_subset_movingCoefficientLower, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.relativeTrack_subset_movingCoefficientLower, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.commonLabels_eq_nativeSupports, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "definition"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView_nativeReadback, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView_class_readback, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.nativeLowerTrace_limit_mem, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.movingStripCoefficientView, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "definition"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.relativeStripCoefficientView, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "definition"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.movingStripCoefficientView_map, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.relativeStripCoefficientView_map, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.endpointStripCoefficientView, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "definition"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.installedMovingCoefficientClass, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "definition"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.installedMovingCoefficientClass_readback, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView_energy, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView_originalLowerTrace, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.profileCoefficientView, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "definition"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.profileCoefficientView_readback, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.profileCoefficientClass, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "definition"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.profileCoefficientClass_readback, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.physicalBoundaryLimits_coefficientTraces, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.endpointStripCoefficientView_readback, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedK_originalReadback, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedK_originalClass, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedH_originalReadback, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedH_originalClass, `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.OriginalContract, "theorem")]
  unless owners.size == 3 && required.size == 34 do
    throwError "Moving coefficient labels implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.movingCoefficientHeightImage,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.movingCoefficientLower,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.coefficientView,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.movingStripCoefficientView,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.relativeStripCoefficientView,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.endpointStripCoefficientView,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.installedMovingCoefficientClass,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.profileCoefficientView,
    `JainFirst.Unconditional.ContinuationMovingCoefficientLabels.profileCoefficientClass]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Moving coefficient labels contract definition absent from inventory: {contractName}"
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
      throwError m!"Duplicate moving-coefficient-labels implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing moving-coefficient-labels implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Moving-coefficient-labels owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Moving-coefficient-labels owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Moving-coefficient-labels owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationMovingCoefficientLabels." then
      unless owners.contains imp.module do
        throwError m!"Imported moving-coefficient-labels source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate moving-coefficient-labels required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required moving-coefficient-labels head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported moving-coefficient-labels public head: {name}"
    if isPrivateName name then
      throwError m!"Required moving-coefficient-labels public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required moving-coefficient-labels head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required moving-coefficient-labels head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required moving-coefficient-labels head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required moving-coefficient-labels head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required moving-coefficient-labels head has an open elaborated type: {name}"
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
        throwError m!"Incomplete moving-coefficient-labels public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_MOVING_LABELS_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Moving coefficient labels contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Moving coefficient labels contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete moving coefficient labels contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_MOVING_LABELS_CONTRACT {contractRow.compress}"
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
      throwError m!"Moving-coefficient-labels actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Moving-coefficient-labels actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive moving-coefficient-labels axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Actual-origin declaration has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete actual-origin declaration type rendering: {name}"
      let row := Json.mkObj [
        ("type", toJson renderedType),
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"CONTINUATION_MOVING_LABELS_AXIOMS {row.compress}"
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
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CONTINUATION_MOVING_LABELS_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_MOVING_LABELS_TOTAL {summary.compress}"
