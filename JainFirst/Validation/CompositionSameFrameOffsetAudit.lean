module

public import JainFirst.Validation.CompositionSameFrameOffset
import all JainFirst.Validation.CompositionSameFrameOffset
import Lean

/-! Audit only the same-frame offset implementation. Both public theorem heads
and all declarations actually defined in that module are checked. Imported
frame and physical-residual proofs are dependencies, not owned declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner : Name := `JainFirst.Validation.CompositionSameFrameOffset
  let heads : Array Name := #[
    `JainFirst.Validation.CompositionSameFrameOffset.exists_sameFrame_offset_le_weightedPhysical,
    `JainFirst.Validation.CompositionSameFrameOffset.exists_original_selected_restoration_with_sameFrame_offset]
  let helpers : Array Name := #[
    `JainFirst.Validation.CompositionSameFrameOffset.vertical_readback_at_zero,
    `JainFirst.Validation.CompositionSameFrameOffset.endJetsAt_weaken]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless heads.size == 2 && heads[0]! != heads[1]! do
    throwError "The same-frame offset theorem/guard roster must have two different names"
  unless fullEnv.header.moduleNames.contains owner &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError m!"Same-frame offset requires its actual direct public and import-all origin: {owner}"
  let names : Array Name := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  let closed (e : Expr) : Bool := !e.hasMVar && !e.hasFVar && !e.hasLooseBVars
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  for name in heads do
    unless names.contains name && publicEnv.contains name && !isPrivateName name do
      throwError m!"Missing public theorem in the actual same-frame offset origin: {name}"
    let info := (fullEnv.find? name).get!
    let body ← match info with
      | .thmInfo thm => pure thm.value
      | _ => throwError m!"Wrong kernel kind for same-frame offset public theorem: {name}"
    unless closed info.type && closed body do
      throwError m!"Open public theorem type or proof in same-frame offset: {name}"
    let renderedType ← liftTermElabM do
      withOptions (fun opts =>
        let opts := opts.setBool `pp.deepTerms true
        let opts := opts.set `pp.maxSteps (1000000 : Nat)
        let opts := opts.setBool `pp.proofs true
        let opts := opts.setBool `pp.funBinderTypes true
        opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr info.type).pretty (width := 1000000)
    if renderedType.contains '⋯' then
      throwError m!"Incomplete same-frame offset public theorem type: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson "theorem"),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("proof_fingerprint", toJson ((hash body).toNat)),
      ("type", toJson renderedType)]
    logInfo m!"COMPOSITION_SAME_FRAME_OFFSET_PUBLIC {row.compress}"
  let mut seen : Array Name := #[]
  let mut privateHelpers : Array Name := #[]
  let mut distinct : Array Name := #[]
  for name in names do
    if seen.contains name then
      throwError m!"Repeated same-frame offset declaration: {name}"
    seen := seen.push name
    let info := (fullEnv.find? name).get!
    let body := info.value? (allowOpaque := true)
    unless closed info.type do
      throwError m!"Open same-frame offset owned type: {name}"
    if let some value := body then
      unless closed value do
        throwError m!"Open same-frame offset owned body: {name}"
    if isPrivateName name && helpers.contains (privateToUserName name) then
      unless kindOf info == "theorem" do
        throwError m!"Wrong kernel kind for same-frame offset private helper: {name}"
      privateHelpers := privateHelpers.push (privateToUserName name)
    let axioms ← collectAxioms name
    if heads.contains name then
      unless axioms.size == allowed.size && allowed.all (fun a ↦ axioms.contains a) do
        throwError m!"Exact Std3 guard mismatch for same-frame offset theorem: {name}"
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive same-frame offset axiom in {name}: {axiomName}"
      unless distinct.contains axiomName do
        distinct := distinct.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson (heads.contains name)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("body_fingerprint", toJson (body.map (fun e ↦ (hash e).toNat))),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPOSITION_SAME_FRAME_OFFSET_AXIOMS {row.compress}"
  unless privateHelpers.size == helpers.size && helpers.all (fun h ↦ privateHelpers.contains h) do
    throwError "Missing or duplicated original same-frame offset private theorem helper"
  unless distinct.size == allowed.size && allowed.all (fun a ↦ distinct.contains a) do
    throwError "The exhaustive same-frame offset axiom union is not Std3"
  let summary := Json.mkObj [
    ("modules", toJson (1 : Nat)),
    ("module", toJson owner.toString),
    ("declarations", toJson seen.size),
    ("private", toJson ((seen.filter isPrivateName).size)),
    ("exported", toJson ((seen.filter publicEnv.contains).size)),
    ("required_public", toJson heads.size),
    ("required_theorems", toJson heads.size),
    ("literal_guard_heads", toJson heads.size),
    ("expanded_public_types", toJson heads.size),
    ("closed_private_theorem_helpers", toJson privateHelpers.size),
    ("public_head_order", toJson (heads.map Name.toString)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((distinct.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPOSITION_SAME_FRAME_OFFSET_TOTAL {summary.compress}"
