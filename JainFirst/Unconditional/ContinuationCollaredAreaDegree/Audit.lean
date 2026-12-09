module

public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedApplication
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedRelativeApplication
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperDegree
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperFrozenDegree
import all JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses
import all JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core
import all JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree
import all JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedApplication
import all JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedRelativeApplication
import all JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea
import all JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperDegree
import all JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperFrozenDegree
import Lean

/-! Exhaustive actual-origin and recursive Std3 audit.
Every implementation origin, including private and generated declarations,
is inspected. Public heads must be exported by the correct original module.
Compiler/audit success does not replace independent original-contract review. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses,
    `JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core,
    `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree,
    `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedApplication,
    `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedRelativeApplication,
    `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea,
    `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperDegree,
    `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperFrozenDegree]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.actualCollaredClass_area_eq_originalDegree_of_endClocks, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.retainedCappedWindow_area_eq_originalDegree, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.retainedRelativeCappedWindow_area_eq_originalDegree, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_eq_two_pi_mul_originalDegree, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairArea_eq_two_pi_mul_originalDegree, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairArea_sub_eq_two_pi_mul_originalDegree_sub, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairArea_eq_neg_two_pi_mul_originalExponent, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphProjectionPair, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion_mem, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusionPair, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphProjection_inclusion_homology, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion_smooth, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.lowerGraphInclusion_mpullback, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_lowerGraphInclusion, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_lower_eq_original, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.movingEvaluation_lower_disc_eq_original, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_lower_eq_two_pi_mul_originalDegree, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_actualCollaredArea_eq_originalDegree, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_cappedArea_eq_originalDegree_of_originalPacketWeight, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_actualCollaredArea_eq_originalDegree, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedRelativeApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_area_eq_originalDegree_of_originalPacketWeight, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.SelectedRelativeApplication, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.upperRemainingAssembly_smooth, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.upperRemainingAssembly_mpullback, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_upper_eq_trace_add_originalStage, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.pairDiscArea_upper_eq_two_pi_mul_originalDegree, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperDegree, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.upperRemainingPair_selected_degree_zero, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperFrozenDegree, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredAreaDegree.actualUpperDegrees_sum, `JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperFrozenDegree, "theorem")]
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
      throwError m!"Duplicate collared-area-degree implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing collared-area-degree implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Collared-area-degree owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Collared-area-degree owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Collared-area-degree owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationCollaredAreaDegree." then
      unless owners.contains imp.module do
        throwError m!"Imported collared-area-degree source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate collared-area-degree required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required collared-area-degree head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported collared-area-degree public head: {name}"
    if isPrivateName name then
      throwError m!"Required collared-area-degree public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required collared-area-degree head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required collared-area-degree head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required collared-area-degree head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required collared-area-degree head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required collared-area-degree head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        -- Keep readable notation, but print every proof term and binder type.
        -- Reject any remaining finite-budget omission below.
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty
      if renderedType.contains '⋯' then
        throwError m!"Incomplete collared-area-degree public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"COLLARED_AREA_DEGREE_PUBLIC {row.compress}"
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
      throwError m!"Collared-area-degree actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Collared-area-degree actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive collared-area-degree axiom in {name}: {axiomName}"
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
      logInfo m!"COLLARED_AREA_DEGREE_AXIOMS {row.compress}"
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
    logInfo m!"COLLARED_AREA_DEGREE_ORIGIN {summary.compress}"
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
  logInfo m!"COLLARED_AREA_DEGREE_TOTAL {summary.compress}"
