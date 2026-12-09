module

public import JainFirst.Unconditional.OutputRootAlignment.Main
import all JainFirst.Unconditional.OutputRootAlignment.Main
import Lean

/-!
# Exhaustive source-origin audit of the additive output-root prototype

This audit checks every implementation declaration, including private and
generated names. It certifies no compactification or migration acceptance.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[`JainFirst.Unconditional.OutputRootAlignment.Main]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.OutputRootAlignment.endPaths_zero,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.ExternalEndsAlong,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "definition"),
    (`JainFirst.Unconditional.OutputRootAlignment.OutputAnchoredAlong,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "definition"),
    (`JainFirst.Unconditional.OutputRootAlignment.OutputAnchoredParametrizedConverges,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "definition"),
    (`JainFirst.Unconditional.OutputRootAlignment.OutputAnchoredFullConverges,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "definition"),
    (`JainFirst.Unconditional.OutputRootAlignment.OutputAnchoredConvergenceRealization,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "definition"),
    (`JainFirst.Unconditional.OutputRootAlignment.parametrized_forget,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.along_output_puncture_limit,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.along_output_puncture_exists,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.parametrized_root_output,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.full_of_parametrized,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.full_forget,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.transport_external_anchor,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.realization_old_forward,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.full_eqvGen_iff,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.full_reparametrizes_iff,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.full_root_output,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.not_full_of_rootEnds_nil,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.not_full_rerootedFaceBuilding,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.old_rerooted_limit_excluded,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem"),
    (`JainFirst.Unconditional.OutputRootAlignment.not_original_realization_of_face_limit,
      `JainFirst.Unconditional.OutputRootAlignment.Main, "theorem")]
  unless owners.size == 1 do
    throwError "Output-root alignment prototype requires one implementation origin"
  unless required.size == 21 do
    throwError "Output-root alignment prototype public-head inventory changed"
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
      throwError m!"Duplicate output-root alignment prototype implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing output-root alignment prototype implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Output-root alignment prototype owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Output-root alignment prototype owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Output-root alignment prototype owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.OutputRootAlignment." then
      unless owners.contains imp.module do
        throwError m!"Imported output-root alignment prototype source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate output-root alignment prototype required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required output-root alignment prototype head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported output-root alignment prototype public head: {name}"
    if isPrivateName name then
      throwError m!"Required output-root alignment prototype public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required output-root alignment prototype head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required output-root alignment prototype head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required output-root alignment prototype head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required output-root alignment prototype head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required output-root alignment prototype head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"OUTPUT_ROOT_ALIGNMENT_PUBLIC {row.compress}"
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
      throwError m!"Output-root alignment prototype actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Output-root alignment prototype actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive output-root alignment prototype axiom in {name}: {axiomName}"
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
      logInfo m!"OUTPUT_ROOT_ALIGNMENT_AXIOMS {row.compress}"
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
    logInfo m!"OUTPUT_ROOT_ALIGNMENT_ORIGIN {summary.compress}"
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
  logInfo m!"OUTPUT_ROOT_ALIGNMENT_TOTAL {summary.compress}"
