module

public import JainFirst.Unconditional.MovingCompositionFrames.Offset
import all JainFirst.Unconditional.MovingCompositionFrames.Offset
import Lean

/-! Audit the application of the completed residual bound to the already held
moving frames. The norm-transfer supplier and the moving-frame construction
are dependencies, not owned declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner : Name := `JainFirst.Unconditional.MovingCompositionFrames.Offset
  let head : Name :=
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition_sameFrame_offset
  let helpers : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingOffsetConsumerTraceAtlas,
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingOffsetConsumerTraceManifold,
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingOffsetConsumerBaseFinite,
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingOffsetConsumerJetProper,
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingOffsetConsumerL4]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  unless fullEnv.header.moduleNames.contains owner &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) &&
      env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError m!"Held offset requires its actual direct public and import-all origin: {owner}"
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
  unless names.contains head && publicEnv.contains head && !isPrivateName head do
    throwError m!"Missing public theorem from the actual held offset origin: {head}"
  let info := (fullEnv.find? head).get!
  let proof ← match info with
    | .thmInfo thm => pure thm.value
    | _ => throwError m!"Wrong public kernel kind for held offset: {head}"
  unless closed info.type && closed proof do
    throwError m!"Open held offset theorem type or proof: {head}"
  let renderedType ← liftTermElabM do
    withOptions (fun opts =>
      let opts := opts.setBool `pp.deepTerms true
      let opts := opts.set `pp.maxSteps (1000000 : Nat)
      let opts := opts.setBool `pp.proofs true
      let opts := opts.setBool `pp.funBinderTypes true
      opts.setBool `pp.letVarTypes true) do
      return (← Meta.ppExpr info.type).pretty (width := 1000000)
  if renderedType.contains '⋯' then
    throwError m!"Incomplete held offset public theorem type: {head}"
  let publicRow := Json.mkObj [
    ("name", toJson head.toString),
    ("module", toJson owner.toString),
    ("kind", toJson "theorem"),
    ("level_parameters", toJson (info.levelParams.map Name.toString)),
    ("type_fingerprint", toJson ((hash info.type).toNat)),
    ("proof_fingerprint", toJson ((hash proof).toNat)),
    ("type", toJson renderedType)]
  logInfo m!"MOVING_COMPOSITION_HELD_OFFSET_PUBLIC {publicRow.compress}"
  let mut seen : Array Name := #[]
  let mut authoredInstances : Array Name := #[]
  let mut distinct : Array Name := #[]
  for name in names do
    if seen.contains name then
      throwError m!"Repeated held offset declaration: {name}"
    seen := seen.push name
    let owned := (fullEnv.find? name).get!
    let body := owned.value? (allowOpaque := true)
    unless closed owned.type do
      throwError m!"Open held offset owned type: {name}"
    if let some value := body then
      unless closed value do
        throwError m!"Open held offset owned body: {name}"
    let sourceName := if isPrivateName name then privateToUserName name else name
    if helpers.contains sourceName then
      if authoredInstances.contains sourceName then
        throwError m!"Duplicated held offset authored local instance: {sourceName}"
      authoredInstances := authoredInstances.push sourceName
    let axioms ← collectAxioms name
    if name == head then
      unless axioms.size == allowed.size && allowed.all (fun a ↦ axioms.contains a) do
        throwError m!"Exact Std3 guard mismatch for held offset theorem: {name}"
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive held offset axiom in {name}: {axiomName}"
      unless distinct.contains axiomName do
        distinct := distinct.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf owned)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson (name == head)),
      ("authored_local_instance", toJson (helpers.contains sourceName)),
      ("type_fingerprint", toJson ((hash owned.type).toNat)),
      ("body_fingerprint", toJson (body.map (fun e ↦ (hash e).toNat))),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"MOVING_COMPOSITION_HELD_OFFSET_AXIOMS {row.compress}"
  unless authoredInstances.size == helpers.size &&
      helpers.all (fun h ↦ authoredInstances.contains h) do
    throwError "Missing original held offset authored local instance"
  unless distinct.size == allowed.size && allowed.all (fun a ↦ distinct.contains a) do
    throwError "The exhaustive held offset axiom union is not Std3"
  let summary := Json.mkObj [
    ("modules", toJson (1 : Nat)),
    ("module", toJson owner.toString),
    ("declarations", toJson seen.size),
    ("private", toJson ((seen.filter isPrivateName).size)),
    ("exported", toJson ((seen.filter publicEnv.contains).size)),
    ("required_public", toJson (1 : Nat)),
    ("required_theorems", toJson (1 : Nat)),
    ("literal_guard_heads", toJson (1 : Nat)),
    ("expanded_public_types", toJson (1 : Nat)),
    ("authored_local_instances", toJson authoredInstances.size),
    ("public_head_order", toJson ([head].map Name.toString)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((distinct.qsort Name.quickLt).map Name.toString))]
  logInfo m!"MOVING_COMPOSITION_HELD_OFFSET_TOTAL {summary.compress}"
