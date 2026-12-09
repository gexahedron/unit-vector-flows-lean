module

import Lean

open Lean

namespace DiscPhysicalEquationTypeDag

def schema : String := "disc-physical-equation-expr-dag-1da18/v1"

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

end DiscPhysicalEquationTypeDag

open Lean Elab Command

-- Structural codec fixtures only; these are not mathematical acceptance evidence.
run_cmd do
  let base := Name.str .anonymous "fixture"
  let u := Name.str base "u"
  let v := Name.num base 7
  let x := Name.str base "x"
  let y := Name.str base "y"
  let numberName := Name.num base 1
  let stringName := Name.str base "1"
  let a := Expr.sort (.param u)
  let b := Expr.sort (.param v)
  let fixtures : Array (String × Expr) := #[
    ("binder-name-and-kind", .app (.lam x a (.bvar 0) .implicit)
      (.lam y a (.bvar 0) .instImplicit)),
    ("forall-and-strict-binder", .forallE x a (.bvar 0) .strictImplicit),
    ("name-num-versus-str", .app (.const numberName [.max (.param u) (.param v)])
      (.const stringName [.max (.param v) (.param u)])),
    ("universe-constructor-order", .app (.sort (.succ (.imax .zero (.param u))))
      (.sort (.imax (.param u) .zero))),
    ("let-nondep", .app (.letE x a b (.bvar 0) true)
      (.letE x a b (.bvar 0) false)),
    ("literals-and-projection", .proj numberName 3
      (.app (.lit (.natVal 123456789012345678901234567890)) (.lit (.strVal "α\\\"β"))))]
  for (label, expression) in fixtures do
    match DiscPhysicalEquationTypeDag.checkedEncoding expression [u,v] with
    | .error error => throwError m!"Codec fixture failed: {label}: {error}"
    | .ok encoded =>
      logInfo m!"TYPE_DAG_CODEC_FIXTURE {label} {encoded}"
  let rejected : Array Expr := #[
    .mdata {} (.sort .zero),
    .fvar ⟨Name.str base "free"⟩,
    .mvar ⟨Name.str base "hole"⟩,
    .sort (.mvar ⟨Name.str base "universe-hole"⟩),
    .bvar 0]
  for expression in rejected do
    match DiscPhysicalEquationTypeDag.checkedEncoding expression [] with
    | .error _ => pure ()
    | .ok _ => throwError "Codec accepted an open or metadata-bearing fixture"
  logInfo "TYPE_DAG_CODEC_FIXTURES passed; fixture only, no theorem acceptance"
