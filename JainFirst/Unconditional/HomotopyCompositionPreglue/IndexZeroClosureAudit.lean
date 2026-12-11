module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.IndexZeroClosure
public import JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalIndexZeroClosure
import all JainFirst.Unconditional.HomotopyCompositionPreglue.IndexZeroClosure
import all JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalIndexZeroClosure
import Lean

/-! Separate uncompiled audit proposal. It adds complete type/body/recursive-axiom
coverage of both proposed source owners; it does not replace PR246's existing
implementation/audit roots or imply mathematical/compiler acceptance. -/

open Lean Elab Command

private def indexZeroClosureEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => indexZeroClosureEraseIndent f
  | .append f g => .append (indexZeroClosureEraseIndent f) (indexZeroClosureEraseIndent g)
  | .group f behavior => .group (indexZeroClosureEraseIndent f) behavior
  | .tag n f => .tag n (indexZeroClosureEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.HomotopyCompositionPreglue.IndexZeroClosure,
    `JainFirst.Unconditional.HomotopyCompositionPreglue.OriginalIndexZeroClosure]
  let required : Array (Name × Name) := #[
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.native_index_zero_of_fullMap_tendsto_retained,
      owners[0]!),
    (`JainFirst.Unconditional.HomotopyCompositionPreglue.native_index_zero_of_fullMap_tendsto_original,
      owners[1]!)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let reprExpr := fun (e : Expr) ↦ (indexZeroClosureEraseIndent (repr e)).pretty
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner &&
        env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) &&
        env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Missing direct public/import-all implementation owner: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual-origin implementation inventory: {owner}"
    for (name, expectedOwner) in required do
      if expectedOwner == owner then
        unless names.contains name && publicEnv.contains name && !isPrivateName name do
          throwError m!"Missing/nonpublic/wrong-owner index-zero closure head: {name}"
        let some info := fullEnv.find? name
          | throwError m!"Missing kernel declaration: {name}"
        unless kindOf info == "theorem" do
          throwError m!"Required closure head is not a theorem: {name}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing actual-origin declaration: {name}"
      if info.isUnsafe || info.isPartial || kindOf info == "axiom" then
        throwError m!"Unsafe/partial/axiomatic index-zero implementation: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open index-zero implementation type: {name}"
      let axioms ← withEnv fullEnv (collectAxioms name)
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive index-zero axiom: {name}: {axiomName}"
      let typeRepr := reprExpr info.type
      let body ← match info.value? (allowOpaque := true) with
        | some value => do
          if value.hasMVar || value.hasFVar || value.hasLooseBVars then
            throwError m!"Open index-zero implementation body: {name}"
          let valueRepr := reprExpr value
          if valueRepr.contains '⋯' then
            throwError m!"Truncated index-zero body: {name}"
          pure (toJson valueRepr)
        | none => pure Json.null
      if typeRepr.contains '⋯' then
        throwError m!"Truncated index-zero type: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString), ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)), ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name && !isPrivateName name)),
        ("required_public", toJson (required.any (fun entry ↦ entry.1 == name))),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson typeRepr), ("body", body),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"PR246_INDEX_ZERO_CLOSURE_DECLARATION {row.compress}"
    logInfo m!"PR246_INDEX_ZERO_CLOSURE_ORIGIN owner={owner} declarations={names.size} recursive_axioms=std3"
