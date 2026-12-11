module

public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected
import all JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected
import Lean

/-!
# Exhaustive actual-origin audit for retained compact relative Fredholmness

All five required public heads must originate in the implementation
module with the required declaration kind. Every actual-origin declaration,
including private/generated declarations, is recursively checked for
axioms. Complete closed types are printed for independent contract review.
-/

open Lean Elab Command

set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.proofs true
set_option maxHeartbeats 2400000

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Unconditional.RelativeContinuationFredholm.CompactSelected
  let required : Array (Name × String) := #[
    (`JainFirst.Unconditional.RelativeContinuationFredholm.compactRelative_fullEndJets_of_endpointSupplier, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.OriginalCompactRelativeFredholmAt, "definition"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_originalCompactRelativeFredholm_of_endpointSupplier, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_selectedCompactRelative_geometricFredholm, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_ordinaryRelative_geometricFredholm, "theorem")]
  let requiredNames := required.map Prod.fst
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Compact-selected implementation module is missing"
  unless env.imports.any (fun imp => imp.module == owner && imp.isExported) do
    throwError "Compact-selected implementation needs a direct public import"
  unless env.imports.any (fun imp => imp.module == owner && imp.importAll) do
    throwError "Compact-selected implementation needs a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ =>
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Compact-selected actual-origin inventory is empty"
  let kindOf : ConstantInfo → String := fun info => match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  for (name, kind) in required do
    unless names.contains name && publicEnv.contains name && !isPrivateName name do
      throwError m!"Compact-selected required declaration is missing, private, or has wrong origin: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing compact-selected required kernel information: {name}"
    unless kindOf info == kind do
      throwError m!"Wrong compact-selected required declaration kind: {name}"
  let mut observedAxioms : Array Name := #[]
  for name in names do
    let some info := fullEnv.find? name
      | throwError m!"Missing compact-selected actual-origin declaration: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Compact-selected declaration has an open elaborated type: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive compact-selected axiom in {name}: {axiomName}"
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
      throwError m!"Incomplete compact-selected type rendering: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson (requiredNames.contains name)),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("type", toJson renderedType),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"RELATIVE_COMPACT_SELECTED_DECLARATION {row.compress}"
  let summary := Json.mkObj [
    ("module", toJson owner.toString),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("exported", toJson ((names.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"RELATIVE_COMPACT_SELECTED_ORIGIN {summary.compress}"

