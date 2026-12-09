module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingZero
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingEndJets
import all JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingZero
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingEndJets
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment
import Lean

/-! Exhaustive actual-origin, full-public-type, definition-body and recursive
Std3 audit for the constructed moving relative-section contribution.
The origin and public-head inventories are explicit; private/generated
constants are enumerated by actual module ownership, not a name prefix.
Record constructors are required so every geometric field is exposed.
Proposition-valued instance bodies are inspected only at the two exact names
listed below. This audit grants no acceptance to uncompiled implementation
roots or unqualified inherited dependencies. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingZero,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingEndJets,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointVertical, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointHorizontal, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointDomain, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.vertical_atParameter, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.horizontal_atParameter, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.mem_jointDomain_iff, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointPrincipal, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointZeroth, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointPrincipal_atParameter, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointZeroth_atParameter, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.contDiffOn_jointCoefficients, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointCoefficients_match_native, `JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout.normalizeSphere, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout.contMDiffOn_normalizeSphere, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout.normalizeSphere_inclusion, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout.fullAmbientNormalize, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout.contMDiffOn_fullAmbientNormalize, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout.fullAmbientNormalize_inclusion, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referenceClock_common_tails, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referenceClock_at_boundedLength, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_referenceClock_firstJetBound, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referencePullback_smooth, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_reference_fullAmbientFrameBounded, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_reference_ambient_firstJetBound, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.ReferenceFeature, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.ReferenceJet, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referenceFeatureFinite, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referenceJetProper, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.mk, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference, "constructor"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_movingReferenceReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referenceBraneImage_cocycle, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.relativeTube_ends, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.relativeTube_sides, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.relativeTube_lower_tangent, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.relativeTube_upper_tangent, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_coefficients_of_retained_readout, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoefficients, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_gauge_core_zero_iff_nativeEquation, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingZero, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.nativeRelativeContinuation_gauge_completed_zero_weakEquation, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingZero, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_movingRelative_nativeContinuationSection, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.movingRelativeContinuation_fullEndJets_of_actualRates, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingEndJets, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.movingRelativeContinuation_fullEndJets_of_retainedRates, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingEndJets, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedReferenceLowerGauge_eq_actualLower, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.retainedReferenceUpperGauge_eq_actualUpper, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingReferenceReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingReferenceReadout.actualLowerTangent, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingReferenceReadout.actualUpperTangent, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_retainedMovingReferenceReadout, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingNativeSectionAt, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_retainedMovingRelative_nativeContinuationSection, `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingSelectedAttachment, "theorem")]
  let bodyNames : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointVertical,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointHorizontal,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointDomain,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointPrincipal,
    `JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.jointZeroth,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout.normalizeSphere,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout.fullAmbientNormalize,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.ReferenceFeature,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.ReferenceJet,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referenceFeatureFinite,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referenceJetProper,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingReferenceReadout,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RetainedMovingNativeSectionAt]
  let instanceProofBodies : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referenceFeatureFinite,
    `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.referenceJetProper]
  unless owners.size == 11 && required.size == 50 &&
      bodyNames.size == 13 && instanceProofBodies.size == 2 do
    throwError "Constructed moving-section audit inventory cardinality changed"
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
      throwError m!"Duplicate constructed moving-section owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing constructed moving-section owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Constructed moving-section owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Constructed moving-section owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Constructed moving-section owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Pairwise.NativeRelativeContinuationSection" then
      unless owners.contains imp.module do
        throwError m!"Direct moving-section import missing from origin inventory: {imp.module}"
  for bodyName in bodyNames do
    unless required.any (fun row ↦ row.1 == bodyName &&
        (row.2.2 == "definition" ||
          (row.2.2 == "theorem" && instanceProofBodies.contains bodyName))) do
      throwError m!"Expanded body is absent from its required declaration inventory: {bodyName}"
  for (name, _, kind) in required do
    if kind == "definition" && !bodyNames.contains name then
      throwError m!"Required definition is absent from body inventory: {name}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate constructed moving-section public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Constructed moving-section public head has unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported constructed moving-section public head: {name}"
    if isPrivateName name then
      throwError m!"Required constructed moving-section public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Constructed moving-section public head lacks actual origin: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Constructed moving-section public head has wrong actual origin: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Constructed moving-section public head absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Constructed moving-section declaration kind differs for {name}: {kindOf info}, expected {expectedKind}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Constructed moving-section public type is open: {name}"
      let renderedType ← liftTermElabM do
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Constructed moving-section public type rendering is incomplete: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"MOVING_CONSTRUCTED_PUBLIC {row.compress}"
      if bodyNames.contains name then
        let body ← match info with
          | .defnInfo d => pure d.value
          | .thmInfo d =>
            if instanceProofBodies.contains name then pure d.value
            else throwError m!"Unapproved theorem body in constructed moving-section audit: {name}"
          | _ => throwError m!"Expanded moving-section head has unsupported kind: {name}"
        if body.hasMVar || body.hasFVar || body.hasLooseBVars then
          throwError m!"Constructed moving-section body is open: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
            let opts := opts.setBool `pp.deepTerms true
            let opts := opts.set `pp.maxSteps (1000000 : Nat)
            let opts := opts.setBool `pp.proofs true
            let opts := opts.setBool `pp.funBinderTypes true
            opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr body).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Constructed moving-section body rendering is incomplete: {name}"
        let bodyRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson expectedKind),
          ("body_fingerprint", toJson ((hash body).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"MOVING_CONSTRUCTED_BODY {bodyRow.compress}"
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
      throwError m!"Constructed moving-section origin is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Constructed moving-section declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive constructed moving-section axiom in {name}: {axiomName}"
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
      logInfo m!"MOVING_CONSTRUCTED_AXIOMS {row.compress}"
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
    logInfo m!"MOVING_CONSTRUCTED_ORIGIN {summary.compress}"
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
    ("expanded_bodies", toJson bodyNames.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"MOVING_CONSTRUCTED_TOTAL {summary.compress}"
