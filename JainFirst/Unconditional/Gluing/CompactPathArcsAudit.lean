module

public import JainFirst.Unconditional.Gluing.CompactPathArcs
import all JainFirst.Unconditional.Gluing.CompactPathArcs
import Lean

/-!
# Exhaustive original-module audit for contained compact-path arcs

Both exact endpoint-arc theorems must originate in the implementation
module and be kernel theorems. Every actual-origin declaration, including
the private trimming and chart lemmas and generated declarations, is
recursively checked against the three standard axioms. Complete closed
types are printed for independent original-contract review.
-/

open Lean Elab Command

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.proofs true
set_option maxHeartbeats 3200000

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Unconditional.Gluing.CompactPathArcs
  let required : Array Name := #[
    `JainFirst.Unconditional.CompactPathArcs.exists_injective_path_range_subset,
    `JainFirst.Unconditional.CompactPathArcs.exists_injective_path_of_compact_interval]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Compact-path-arcs implementation module is missing"
  unless env.imports.any (fun imp => imp.module == owner && imp.isExported) do
    throwError "Compact-path-arcs implementation needs a direct public import"
  unless env.imports.any (fun imp => imp.module == owner && imp.importAll) do
    throwError "Compact-path-arcs implementation needs a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ =>
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Compact-path-arcs actual-origin inventory is empty"
  unless required.size == 2 do
    throwError "Compact-path-arcs audit requires exactly two public theorem heads"
  for name in required do
    unless names.contains name && publicEnv.contains name && !isPrivateName name do
      throwError m!"Compact-path-arcs required theorem is missing, private, or has wrong origin: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Compact-path-arcs required declaration has no kernel information: {name}"
    match info with
    | .thmInfo _ => pure ()
    | _ => throwError m!"Compact-path-arcs required public head is not a theorem: {name}"
  let kindOf : ConstantInfo → String := fun info => match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut observedAxioms : Array Name := #[]
  for name in names do
    let some info := fullEnv.find? name
      | throwError m!"Missing compact-path-arcs actual-origin declaration: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Compact-path-arcs declaration has an open elaborated type: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive compact-path-arcs axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let renderedType ← liftTermElabM do
      withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr info.type).pretty (width := 1000000)
    if renderedType.contains '⋯' then
      throwError m!"Incomplete compact-path-arcs type rendering: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson (required.contains name)),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("type", toJson renderedType),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPACT_PATH_ARCS_DECLARATION {row.compress}"
  let summary := Json.mkObj [
    ("module", toJson owner.toString),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("exported", toJson ((names.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_PATH_ARCS_ORIGIN {summary.compress}"
