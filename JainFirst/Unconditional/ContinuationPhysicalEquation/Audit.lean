module

public import JainFirst.Unconditional.ContinuationPhysicalEquation.Generic
public import JainFirst.Unconditional.ContinuationPhysicalEquation.Family
public import JainFirst.Unconditional.ContinuationPhysicalEquation.Retained
public import JainFirst.Unconditional.ContinuationPhysicalEquation.Paper
import all JainFirst.Unconditional.ContinuationPhysicalEquation.Generic
import all JainFirst.Unconditional.ContinuationPhysicalEquation.Family
import all JainFirst.Unconditional.ContinuationPhysicalEquation.Retained
import all JainFirst.Unconditional.ContinuationPhysicalEquation.Paper
import Lean

/-! Exhaustive actual-origin, full-type and standard-three-axiom audit of
continuation physical-equation recovery. Every private/generated declaration
from all four implementation origins is included. Complete public types are
serialized as exact Expr DAGs and roundtrip-checked by strict Expr.equal.
The literal bodies of the two quantified family predicates are also recorded.
This audit does not establish correction existence or smooth recovery. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

open Lean Elab Command

namespace ContinuationPhysicalEquationTypeDag

def schema : String := "continuation-physical-equation-expr-dag-4b60/v1"

structure Encoder where
  names : Array Json := #[]
  nameIds : Std.HashMap Name Nat := {}
  levels : Array Json := #[]
  levelIds : Std.HashMap Level Nat := {}
  expressions : Array Json := #[]
  expressionIds : ExprStructMap Nat := {}

abbrev EncodeM := StateT Encoder (Except String)

private def row (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

partial def encodeName (name : Name) : EncodeM Nat := do
  if let some index := (← get).nameIds[name]? then
    return index
  let encoded ← match name with
    | .anonymous => pure (row "anonymous")
    | .str parent value => do
      let p ← encodeName parent
      pure (row "str" #[toJson p, toJson value])
    | .num parent value => do
      let p ← encodeName parent
      pure (row "num" #[toJson p, toJson value])
  let index := (← get).names.size
  modify fun state ↦ { state with
    names := state.names.push encoded
    nameIds := state.nameIds.insert name index }
  return index

partial def encodeLevel (level : Level) : EncodeM Nat := do
  -- Level BEq is strict structural equality; Level.isEquiv is not used.
  if let some index := (← get).levelIds[level]? then
    return index
  let encoded ← match level with
    | .zero => pure (row "zero")
    | .succ child => do
      pure (row "succ" #[toJson (← encodeLevel child)])
    | .max left right => do
      let a ← encodeLevel left
      let b ← encodeLevel right
      pure (row "max" #[toJson a, toJson b])
    | .imax left right => do
      let a ← encodeLevel left
      let b ← encodeLevel right
      pure (row "imax" #[toJson a, toJson b])
    | .param name => do
      pure (row "param" #[toJson (← encodeName name)])
    | .mvar _ => throw "Unresolved universe metavariable in public type"
  let index := (← get).levels.size
  modify fun state ↦ { state with
    levels := state.levels.push encoded
    levelIds := state.levelIds.insert level index }
  return index

private def binderTag : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

partial def encodeExpr (expression : Expr) : EncodeM Nat := do
  -- ExprStructMap uses Expr.equal, retaining binder names and binder kinds.
  -- Ordinary BEq Expr is intentionally unsuitable for this serialization.
  if let some index := (← get).expressionIds[ExprStructEq.mk expression]? then
    return index
  let encoded ← match expression with
    | .bvar index => pure (row "bvar" #[toJson index])
    | .sort level => do
      pure (row "sort" #[toJson (← encodeLevel level)])
    | .const name levels => do
      let n ← encodeName name
      let ls ← levels.toArray.mapM encodeLevel
      pure (row "const" #[toJson n, toJson ls])
    | .app function argument => do
      let f ← encodeExpr function
      let a ← encodeExpr argument
      pure (row "app" #[toJson f, toJson a])
    | .lam name type body binder => do
      let n ← encodeName name
      let t ← encodeExpr type
      let b ← encodeExpr body
      pure (row "lam" #[toJson n, toJson t, toJson b, toJson (binderTag binder)])
    | .forallE name type body binder => do
      let n ← encodeName name
      let t ← encodeExpr type
      let b ← encodeExpr body
      pure (row "forallE" #[toJson n, toJson t, toJson b, toJson (binderTag binder)])
    | .letE name type value body nondep => do
      let n ← encodeName name
      let t ← encodeExpr type
      let v ← encodeExpr value
      let b ← encodeExpr body
      pure (row "letE" #[toJson n, toJson t, toJson v, toJson b, toJson nondep])
    | .lit (.natVal value) => pure (row "litNat" #[toJson value])
    | .lit (.strVal value) => pure (row "litStr" #[toJson value])
    | .proj name index body => do
      let n ← encodeName name
      let b ← encodeExpr body
      pure (row "proj" #[toJson n, toJson index, toJson b])
    | .fvar _ => throw "Free variable in public type"
    | .mvar _ => throw "Unresolved expression metavariable in public type"
    | .mdata _ _ => throw "Metadata in public type requires an explicitly extended lossless codec"
  let index := (← get).expressions.size
  modify fun state ↦ { state with
    expressions := state.expressions.push encoded
    expressionIds := state.expressionIds.insert (ExprStructEq.mk expression) index }
  return index

def encode (expression : Expr) (parameters : List Name) : Except String Json := do
  let ((root, universes), state) ← (do
    let root ← encodeExpr expression
    let universes ← parameters.toArray.mapM encodeName
    pure (root, universes)).run {}
  return Json.mkObj [
    ("schema", toJson schema), ("names", toJson state.names),
    ("levels", toJson state.levels), ("expressions", toJson state.expressions),
    ("root", toJson root), ("universe_parameters", toJson universes)]

private def refer {α : Type} (values : Array α) (reference : Json) : Except String α := do
  let index ← reference.getNat?
  match values[index]? with
  | some value => return value
  | none => throw "Out-of-range or forward reference in public-type DAG"

private def binderOfTag : String → Except String BinderInfo
  | "default" => pure .default
  | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit
  | "instImplicit" => pure .instImplicit
  | _ => throw "Unknown public-type binder kind"

def decode (payload : Json) : Except String (Expr × List Name) := do
  unless (← (← payload.getObjVal? "schema").getStr?) == schema do
    throw "Unknown public-type DAG schema"
  let mut names : Array Name := #[]
  for item in (← (← payload.getObjVal? "names").getArr?) do
    let fields ← item.getArr?
    let name ← match fields.toList with
      | [.str "anonymous"] => pure Name.anonymous
      | [.str "str", parent, .str value] => do
        pure (Name.str (← refer names parent) value)
      | [.str "num", parent, value] => do
        pure (Name.num (← refer names parent) (← value.getNat?))
      | _ => throw "Invalid public-type Name row"
    names := names.push name
  let mut levels : Array Level := #[]
  for item in (← (← payload.getObjVal? "levels").getArr?) do
    let fields ← item.getArr?
    let level ← match fields.toList with
      | [.str "zero"] => pure Level.zero
      | [.str "succ", child] => do
        pure (Level.succ (← refer levels child))
      | [.str "max", left, right] => do
        pure (Level.max (← refer levels left) (← refer levels right))
      | [.str "imax", left, right] => do
        pure (Level.imax (← refer levels left) (← refer levels right))
      | [.str "param", name] => do
        pure (Level.param (← refer names name))
      | _ => throw "Invalid or unresolved public-type universe row"
    levels := levels.push level
  let mut expressions : Array Expr := #[]
  for item in (← (← payload.getObjVal? "expressions").getArr?) do
    let fields ← item.getArr?
    let expression ← match fields.toList with
      | [.str "bvar", index] => do
        pure (Expr.bvar (← index.getNat?))
      | [.str "sort", level] => do
        pure (Expr.sort (← refer levels level))
      | [.str "const", name, universeRows] => do
        let universeIds ← universeRows.getArr?
        let ls ← universeIds.mapM (refer levels)
        pure (Expr.const (← refer names name) ls.toList)
      | [.str "app", function, argument] => do
        pure (Expr.app (← refer expressions function) (← refer expressions argument))
      | [.str "lam", name, type, body, .str binder] => do
        pure (Expr.lam (← refer names name) (← refer expressions type)
          (← refer expressions body) (← binderOfTag binder))
      | [.str "forallE", name, type, body, .str binder] => do
        pure (Expr.forallE (← refer names name) (← refer expressions type)
          (← refer expressions body) (← binderOfTag binder))
      | [.str "letE", name, type, value, body, nondep] => do
        pure (Expr.letE (← refer names name) (← refer expressions type)
          (← refer expressions value) (← refer expressions body) (← nondep.getBool?))
      | [.str "litNat", value] => do
        pure (Expr.lit (.natVal (← value.getNat?)))
      | [.str "litStr", .str value] => pure (Expr.lit (.strVal value))
      | [.str "proj", name, index, body] => do
        pure (Expr.proj (← refer names name) (← index.getNat?) (← refer expressions body))
      | _ => throw "Invalid, open or metadata-bearing public-type expression row"
    expressions := expressions.push expression
  let expression ← refer expressions (← payload.getObjVal? "root")
  let parameterIds ← (← payload.getObjVal? "universe_parameters").getArr?
  let parameters ← parameterIds.mapM (refer names)
  return (expression, parameters.toList)

def checkedEncoding (expression : Expr) (parameters : List Name) : Except String String := do
  if expression.hasMVar || expression.hasFVar || expression.hasLooseBVars then
    throw "Public type is not closed"
  let payload ← encode expression parameters
  let serialized := payload.compress
  let parsed ← Json.parse serialized
  let (decoded, decodedParameters) ← decode parsed
  unless Expr.equal decoded expression do
    throw "Public-type DAG failed strict Expr.equal roundtrip"
  unless decodedParameters == parameters do
    throw "Public-type DAG changed universe-parameter Names"
  return serialized

end ContinuationPhysicalEquationTypeDag

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationPhysicalEquation.Generic,
    `JainFirst.Unconditional.ContinuationPhysicalEquation.Family,
    `JainFirst.Unconditional.ContinuationPhysicalEquation.Retained,
    `JainFirst.Unconditional.ContinuationPhysicalEquation.Paper]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.physicalEquation_of_core,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Generic, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.physicalEquation_of_smooth,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Generic, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.FamilyPhysicalEquation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Family, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.familyPhysicalEquation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Family, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.original_correction_maps_equation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Family, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.CompactPhysicalEquation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Retained, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.CompactPhysicalEquation.negative,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Retained, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.CompactPhysicalEquation.positive,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Retained, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.compactPhysicalEquation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Retained, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.MovingPhysicalEquation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Retained, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.MovingPhysicalEquation.negative,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Retained, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.MovingPhysicalEquation.positive,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Retained, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.movingPhysicalEquation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Retained, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.PaperPhysicalEquation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Paper, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.paperPhysicalEquation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Paper, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalEquation.retainedPaperFrames_physicalEquation,
      `JainFirst.Unconditional.ContinuationPhysicalEquation.Paper, "theorem")]
  unless owners.size == 4 && required.size == 16 do
    throwError "Continuation physical equation must audit four origins and sixteen complete public heads"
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
      throwError m!"Duplicate continuation physical-equation implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation physical-equation implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation physical-equation owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation physical-equation owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation physical-equation owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationPhysicalEquation." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation physical-equation source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation physical-equation required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation physical-equation head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation physical-equation public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation physical-equation public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation physical-equation head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation physical-equation head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation physical-equation head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation physical-equation head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation physical-equation head has an open elaborated type: {name}"
      let encodedType ← match
          ContinuationPhysicalEquationTypeDag.checkedEncoding info.type info.levelParams with
        | .ok encoded => pure encoded
        | .error error =>
          throwError m!"Lossless continuation physical-equation public type encoding failed: {name}: {error}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type_encoding", toJson ContinuationPhysicalEquationTypeDag.schema),
        ("type_roundtrip", toJson true),
        ("type", toJson encodedType)]
      logInfo m!"CONTINUATION_PHYSICAL_EQUATION_PUBLIC {row.compress}"
      if name == `JainFirst.Unconditional.ContinuationPhysicalEquation.FamilyPhysicalEquation ||
          name == `JainFirst.Unconditional.ContinuationPhysicalEquation.PaperPhysicalEquation then
        let body ← match info with
          | .defnInfo value => pure value.value
          | _ => throwError m!"Expected quantified physical-equation definition: {name}"
        let encodedBody ← match
            ContinuationPhysicalEquationTypeDag.checkedEncoding body info.levelParams with
          | .ok encoded => pure encoded
          | .error error => throwError m!"Lossless definition-body encoding failed: {name}: {error}"
        let bodyRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_encoding", toJson ContinuationPhysicalEquationTypeDag.schema),
          ("body_roundtrip", toJson true),
          ("body", toJson encodedBody)]
        logInfo m!"CONTINUATION_PHYSICAL_EQUATION_BODY {bodyRow.compress}"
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
      throwError m!"Continuation physical-equation actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation physical-equation actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation physical-equation axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_PHYSICAL_EQUATION_AXIOMS {row.compress}"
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
    logInfo m!"CONTINUATION_PHYSICAL_EQUATION_ORIGIN {summary.compress}"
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
  logInfo m!"CONTINUATION_PHYSICAL_EQUATION_TOTAL {summary.compress}"
