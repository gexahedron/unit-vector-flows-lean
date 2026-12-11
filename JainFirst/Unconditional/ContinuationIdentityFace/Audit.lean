module

public import JainFirst.Unconditional.ContinuationIdentityFace.Index
public import JainFirst.Unconditional.ContinuationIdentityFace.Stationary
public import JainFirst.Unconditional.ContinuationIdentityFace.Weights
public import JainFirst.Unconditional.ContinuationIdentityFace.Count
public import JainFirst.Unconditional.ContinuationIdentityFace.Selected
public import JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge
public import JainFirst.Unconditional.ContinuationIdentityFace.ExactConjugacy
public import JainFirst.Unconditional.ContinuationIdentityFace.PrescribedNormalizer
public import JainFirst.Unconditional.ContinuationIdentityFace.SameCompactTube
public import JainFirst.Unconditional.ContinuationIdentityFace.RetainedComparison
public import JainFirst.Unconditional.ContinuationIdentityFace.NativeWeight
public import JainFirst.Unconditional.ContinuationIdentityFace.NativeCount
import all JainFirst.Unconditional.ContinuationIdentityFace.Index
import all JainFirst.Unconditional.ContinuationIdentityFace.Stationary
import all JainFirst.Unconditional.ContinuationIdentityFace.Weights
import all JainFirst.Unconditional.ContinuationIdentityFace.Count
import all JainFirst.Unconditional.ContinuationIdentityFace.Selected
import all JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge
import all JainFirst.Unconditional.ContinuationIdentityFace.ExactConjugacy
import all JainFirst.Unconditional.ContinuationIdentityFace.PrescribedNormalizer
import all JainFirst.Unconditional.ContinuationIdentityFace.SameCompactTube
import all JainFirst.Unconditional.ContinuationIdentityFace.RetainedComparison
import all JainFirst.Unconditional.ContinuationIdentityFace.NativeWeight
import all JainFirst.Unconditional.ContinuationIdentityFace.NativeCount
import Lean

/-! Exhaustive actual-origin and original-public-type audit for the identity-face contribution. Private and generated declarations are included, and recursive axioms are restricted to the standard three. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationIdentityFace.Index,
    `JainFirst.Unconditional.ContinuationIdentityFace.Stationary,
    `JainFirst.Unconditional.ContinuationIdentityFace.Weights,
    `JainFirst.Unconditional.ContinuationIdentityFace.Count,
    `JainFirst.Unconditional.ContinuationIdentityFace.Selected,
    `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge,
    `JainFirst.Unconditional.ContinuationIdentityFace.ExactConjugacy,
    `JainFirst.Unconditional.ContinuationIdentityFace.PrescribedNormalizer,
    `JainFirst.Unconditional.ContinuationIdentityFace.SameCompactTube,
    `JainFirst.Unconditional.ContinuationIdentityFace.RetainedComparison,
    `JainFirst.Unconditional.ContinuationIdentityFace.NativeWeight,
    `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationIdentityFace.stateIndex_eq_levelIndex, `JainFirst.Unconditional.ContinuationIdentityFace.Index, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.stateOperator_isFredholm, `JainFirst.Unconditional.ContinuationIdentityFace.Index, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.stateIndex_pos_of_nonstationary, `JainFirst.Unconditional.ContinuationIdentityFace.Index, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.not_nonstationary_of_stateIndex_zero, `JainFirst.Unconditional.ContinuationIdentityFace.Index, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.identitySlice_index_eq_levelIndex, `JainFirst.Unconditional.ContinuationIdentityFace.Index, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.identitySlice_isFredholm, `JainFirst.Unconditional.ContinuationIdentityFace.Index, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.identitySlice_index_pos_of_nonstationary, `JainFirst.Unconditional.ContinuationIdentityFace.Index, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.identitySlice_not_nonstationary_of_index_zero, `JainFirst.Unconditional.ContinuationIdentityFace.Index, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedData_stationary_levelIndex_zero_of_profile, `JainFirst.Unconditional.ContinuationIdentityFace.Stationary, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedData_outgoing_stationary_levelIndex_zero, `JainFirst.Unconditional.ContinuationIdentityFace.Stationary, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedData_incoming_stationary_levelIndex_zero, `JainFirst.Unconditional.ContinuationIdentityFace.Stationary, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.stationary_autonomousCoefficientClass_eq_zero, `JainFirst.Unconditional.ContinuationIdentityFace.Weights, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.stationary_movingWeight_eq_one, `JainFirst.Unconditional.ContinuationIdentityFace.Weights, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.stationary_installedContinuationWeight_eq_one, `JainFirst.Unconditional.ContinuationIdentityFace.Weights, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.stationary_levelIndex_zero_of_chainEnergyIndex, `JainFirst.Unconditional.ContinuationIdentityFace.Count, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.stateIndex_zero_iff_stationary, `JainFirst.Unconditional.ContinuationIdentityFace.Count, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.endpoints_eq_of_stateIndex_zero, `JainFirst.Unconditional.ContinuationIdentityFace.Count, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.map_eq_chord_of_stateIndex_zero, `JainFirst.Unconditional.ContinuationIdentityFace.Count, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.actualIndexZero_fibre_subsingleton, `JainFirst.Unconditional.ContinuationIdentityFace.Count, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.actualIndexZero_fibre_isEmpty_of_ne, `JainFirst.Unconditional.ContinuationIdentityFace.Count, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.existsUnique_actualIndexZero_stationary, `JainFirst.Unconditional.ContinuationIdentityFace.Count, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.Selected.exists_indexedZeroSection, `JainFirst.Unconditional.ContinuationIdentityFace.Selected, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrame_matrix_injective, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrameGauge, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "definition"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrameGauge_apply, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrameGauge_inverse, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrameGauge_smooth, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.exists_ambientFrameGauge_firstJetBound, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrameGauge_mapsPlanes, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrameFibreMap, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "definition"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrameFibreMap_toFun, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrames_sourceEquiv, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "definition"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.fredholm_index_of_exact_fibreGauge, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.fredholm_index_stripJetOperator_of_exact_fibreGauge, `JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.sectionFrame_firstJetBound, `JainFirst.Unconditional.ContinuationIdentityFace.ExactConjugacy, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.centreSymbols_intertwine_ambientFrameGauge, `JainFirst.Unconditional.ContinuationIdentityFace.ExactConjugacy, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.linearizations_fredholm_index_eq_of_same_normalization, `JainFirst.Unconditional.ContinuationIdentityFace.ExactConjugacy, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.linearizations_fredholm_index_eq_of_same_normalization_planes, `JainFirst.Unconditional.ContinuationIdentityFace.ExactConjugacy, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.exists_actualSpatialSection_with_normalizer, `JainFirst.Unconditional.ContinuationIdentityFace.PrescribedNormalizer, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.spatialTube_value_eq, `JainFirst.Unconditional.ContinuationIdentityFace.SameCompactTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.spatialTubes_shrink_eq_of_compactTube_eq, `JainFirst.Unconditional.ContinuationIdentityFace.SameCompactTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.identity_fderiv_eq_certifiedLinearization_of_same_compactTube, `JainFirst.Unconditional.ContinuationIdentityFace.SameCompactTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.identity_fderiv_eq_certifiedLinearization_of_same_compactTube_planes, `JainFirst.Unconditional.ContinuationIdentityFace.SameCompactTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedNativeSection_fredholm_index, `JainFirst.Unconditional.ContinuationIdentityFace.RetainedComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedNativeSection_index_pos_of_nonstationary, `JainFirst.Unconditional.ContinuationIdentityFace.RetainedComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedNativeSection_not_nonstationary_of_index_zero, `JainFirst.Unconditional.ContinuationIdentityFace.RetainedComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.nativeZero_installedClass_eq_autonomousClass, `JainFirst.Unconditional.ContinuationIdentityFace.NativeWeight, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.nativeZero_stationary_installedClass_eq_zero, `JainFirst.Unconditional.ContinuationIdentityFace.NativeWeight, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.nativeZero_stationary_installedWeight_eq_one, `JainFirst.Unconditional.ContinuationIdentityFace.NativeWeight, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckNativeStrip, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "definition"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckNativeStrip_ordinaryStrip, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckOrdinaryStrip_nativeStrip, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckStripEquiv, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "definition"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckNativeStationary, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "definition"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckNativeStationary_map, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckNativeStationary_stationary, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckStationary_endpoints, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckStationary_unique, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.nativeStarting_stationary_levelIndex_zero, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedNativeSection_index_zero_iff_stationary, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.nativeIndexZero_fibre_subsingleton, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.nativeIndexZero_fibre_isEmpty_of_ne, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.nativeIndexZero_existsUnique_with_weight, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedNativeIndexZero_fibre_subsingleton, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedNativeIndexZero_fibre_isEmpty_of_ne, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.retainedNativeIndexZero_existsUnique_with_weight, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.selectedNativeIdentity_index_zero_iff_stationary, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.selectedNativeIdentity_fibre_subsingleton, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.selectedNativeIdentity_fibre_isEmpty_of_ne, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem"),
    (`JainFirst.Unconditional.ContinuationIdentityFace.selectedNativeIdentity_existsUnique_with_weight, `JainFirst.Unconditional.ContinuationIdentityFace.NativeCount, "theorem")]
  unless owners.size == 12 && required.size == 70 do
    throwError "Identity-face source/public-head inventory changed"
  let contractDefinitions : Array Name := #[`JainFirst.Unconditional.ContinuationIdentityFace.ambientFrameGauge, `JainFirst.Unconditional.ContinuationIdentityFace.ambientFrameFibreMap, `JainFirst.Unconditional.ContinuationIdentityFace.ambientFrames_sourceEquiv, `JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckNativeStrip, `JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckStripEquiv, `JainFirst.Unconditional.ContinuationIdentityFace.zeroNeckNativeStationary]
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
      throwError m!"Duplicate identity-face implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing identity-face implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Identity-face owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Identity-face owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Identity-face owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationIdentityFace." then
      unless owners.contains imp.module do
        throwError m!"Imported identity-face source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate identity-face required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required identity-face head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported identity-face public head: {name}"
    if isPrivateName name then
      throwError m!"Required identity-face public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required identity-face head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required identity-face head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required identity-face head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required identity-face head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required identity-face head has an open elaborated type: {name}"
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
        throwError m!"Incomplete identity-face public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"IDENTITY_FACE_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Identity face contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Identity face contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete identity face contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"IDENTITY_FACE_CONTRACT {contractRow.compress}"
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
      throwError m!"Identity-face actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Identity-face actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive identity-face axiom in {name}: {axiomName}"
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
      logInfo m!"IDENTITY_FACE_AXIOMS {row.compress}"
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
    logInfo m!"IDENTITY_FACE_ORIGIN {summary.compress}"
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
  logInfo m!"IDENTITY_FACE_TOTAL {summary.compress}"
