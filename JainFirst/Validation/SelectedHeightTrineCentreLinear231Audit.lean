module

public import JainFirst.Validation.SelectedHeightTrineCentreLinear231
import all JainFirst.Validation.SelectedHeightTrineCentreLinear231
import Lean

/-!
# Exact-origin audit for V231P

Implementation SHA-256:
a02d12b65b7e529fff7b063cfdadd89f58e3debbbdda120c9c132598d14de84a.
The implementation is byte-identical to the reviewed 27,510-byte V231P source.

This import-only auditor requires the five authored public theorem heads and
all five literal Std3 guard heads. It enumerates every constant whose actual
origin is the one implementation module, including private helpers and
compiler-generated auxiliaries. Each available type and body must be closed;
each recursive axiom dependency must belong to the standard three. Complete
required types, fingerprints, kinds, publicness and actual owners are emitted
for independent semantic review. Generated-origin counts are observed, not
assumed from source spelling.

Scope: a sharper O(epsilon) centre-residual bound on the original selected
height datum, both sides of every retained trine chord, the same W, target
measure, positive scale, frames and complete end paths. Unit scale appears
only in a scalar envelope. There is no new inverse, normalization, correction,
ordinary-face estimate or proof of the active D1 Newton product in this audit.
No compiler or audit result is claimed by these source bytes.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Validation.SelectedHeightTrineCentreLinear231]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.DiscResidual.exists_disc_flowDefect_bound_flat231, `JainFirst.Validation.SelectedHeightTrineCentreLinear231, "theorem"),
    (`JainFirst.Unconditional.DiscResidual.exists_residualNorm_le_linear_unit_profile231, `JainFirst.Validation.SelectedHeightTrineCentreLinear231, "theorem"),
    (`JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_equation_centre_le_unit_envelope231, `JainFirst.Validation.SelectedHeightTrineCentreLinear231, "theorem"),
    (`JainFirst.Unconditional.DiscNonlinear.actual_height_exterior_time_defect_zero231, `JainFirst.Validation.SelectedHeightTrineCentreLinear231, "theorem"),
    (`JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalUniformFrames.actual_trine_centre_linear231, `JainFirst.Validation.SelectedHeightTrineCentreLinear231, "theorem")]
  let guardedHeads : Array Name := #[
    `JainFirst.Unconditional.DiscResidual.exists_disc_flowDefect_bound_flat231,
    `JainFirst.Unconditional.DiscResidual.exists_residualNorm_le_linear_unit_profile231,
    `JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_equation_centre_le_unit_envelope231,
    `JainFirst.Unconditional.DiscNonlinear.actual_height_exterior_time_defect_zero231,
    `JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalUniformFrames.actual_trine_centre_linear231]
  unless owners.size == 1 && required.size == 5 && guardedHeads.size == 5 do
    throwError "Selected-height trine centre linear source/public-guard inventory changed"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 5 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 0 do
    throwError "Selected-height trine centre linear public-head kernel-kind inventory changed"
  let mut seenGuardedHeads : Array Name := #[]
  for name in guardedHeads do
    if seenGuardedHeads.contains name then
      throwError m!"Duplicate selected-height trine centre linear guarded head: {name}"
    seenGuardedHeads := seenGuardedHeads.push name
    unless required.any (fun row ↦ row.1 == name && row.2.2 == "theorem") do
      throwError m!"Selected-height trine centre linear literal guard does not refer to a required theorem: {name}"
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
      throwError m!"Duplicate selected-height trine centre linear implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing selected-height trine centre linear implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Selected-height trine centre linear owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Selected-height trine centre linear owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Selected-height trine centre linear owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Validation.SelectedHeightTrineCentreLinear231" then
      unless owners.contains imp.module do
        throwError m!"Imported selected-height trine centre linear source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate selected-height trine centre linear required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required selected-height trine centre linear head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported selected-height trine centre linear public head: {name}"
    if isPrivateName name then
      throwError m!"Required selected-height trine centre linear public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required selected-height trine centre linear head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required selected-height trine centre linear head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required selected-height trine centre linear head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required selected-height trine centre linear head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required selected-height trine centre linear head has an open elaborated type: {name}"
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
        throwError m!"Incomplete selected-height trine centre linear public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"SELECTED_HEIGHT_TRINE_CENTRE_LINEAR_231P_PUBLIC {row.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Selected-height trine centre linear actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Selected-height trine centre linear actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      if guardedHeads.contains name then
        unless axioms.size == allowed.size && allowed.all (fun axiomName ↦ axioms.contains axiomName) do
          throwError m!"Selected-height trine centre linear literal Std3 guard mismatch in {name}"
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive selected-height trine centre linear axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Selected-height trine centre linear actual-origin declaration has an open type: {name}"
      let body? : Option Expr := match info with
        | .defnInfo declaration => some declaration.value
        | .thmInfo declaration => some declaration.value
        | .opaqueInfo declaration => some declaration.value
        | _ => none
      if let some body := body? then
        if body.hasMVar || body.hasFVar || body.hasLooseBVars then
          throwError m!"Selected-height trine centre linear actual-origin declaration has an open body: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_closed", toJson true),
        ("available_body_closed", toJson true),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"SELECTED_HEIGHT_TRINE_CENTRE_LINEAR_231P_AXIOMS {row.compress}"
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
    logInfo m!"SELECTED_HEIGHT_TRINE_CENTRE_LINEAR_231P_ORIGIN {summary.compress}"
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
    ("literal_guard_heads", toJson guardedHeads.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"SELECTED_HEIGHT_TRINE_CENTRE_LINEAR_231P_TOTAL {summary.compress}"
