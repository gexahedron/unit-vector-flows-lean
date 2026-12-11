module

public import JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections
public import JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative
public import JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity
public import JainFirst.Unconditional.RelativeContinuationUniversal.Section
public import JainFirst.Unconditional.RelativeContinuationUniversal.Actual
public import JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm
public import JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients
import all JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections
import all JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative
import all JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity
import all JainFirst.Unconditional.RelativeContinuationUniversal.Section
import all JainFirst.Unconditional.RelativeContinuationUniversal.Actual
import all JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm
import all JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients
import Lean

/-!
# Actual-origin audit for relative continuation universal surjectivity

INACTIVE SEVEN-ORIGIN V2 CANDIDATE: metadata-free, lossless expression DAGs
with distinct required-type, supplemental-type and definition-body roles.
This copy is uncompiled and does not replace the active six-origin Audit.

The retained packet constructor's full kernel type and the literal section's
full elaborated definition body are mandatory checked payloads. They supplement
the twenty-four required public heads without replacing any actual-origin or
recursive-axiom check.

Every declaration originating in the owned implementation modules is checked,
including private helpers and generated declarations. Required public heads
are checked for their actual origin and declaration kind. Their full kernel
types and the recursive axiom dependencies of every owned declaration are
emitted as machine-readable evidence. Only Lean's three standard foundational
axioms are permitted; in particular, `sorryAx` cannot pass this audit.
-/

open Lean Elab Command

/-- Flush each complete record directly instead of retaining all large kernel
types in the command's message log. The payloads and acceptance checks are
unchanged; phase records identify a resource failure without granting acceptance. -/
private def relativeUniversalAuditEmit (tag : String) (payload : Json) : CommandElabM Unit := do
  liftIO do
    let out ← IO.getStderr
    out.putStrLn ("RELATIVE_CONTINUATION_UNIVERSAL_" ++ tag ++ " " ++ payload.compress)
    out.flush

/- Inactive metadata-free DAG fallback. Every successful required-type payload is
decoded from its actual serialized JSON rows and compared structurally with the
original kernel expression. The active source and evidence format are unchanged. -/

private def relativeUniversalDagSchema : String :=
  "relative-universal-kernel-expr-dag-metadata-free-v2"

private inductive RelativeUniversalDagRole where
  | requiredType
  | supplementalType
  | definitionBody

private def relativeUniversalDagRoleTag : RelativeUniversalDagRole → String
  | .requiredType => "required_type"
  | .supplementalType => "supplemental_type"
  | .definitionBody => "definition_body"

private def relativeUniversalDagNat (n : Nat) : Json :=
  .str (toString n)

private def relativeUniversalDagReadNat (j : Json) : Except String Nat := do
  let text ← j.getStr?
  let some n := text.toNat? | throw "DAG natural is not a decimal string"
  unless toString n == text do
    throw "DAG natural is not in canonical decimal form"
  return n

private def relativeUniversalDagFields (j : Json) (expected : Array String) :
    Except String Unit := do
  let fields ← j.getObj?
  let count := fields.foldl (init := 0) fun n _ _ => n + 1
  unless count == expected.size do
    throw "DAG object has an unexpected number of fields"
  for key in expected do
    discard <| j.getObjVal? key

private def relativeUniversalDagLookup {α : Type} (entries : Array α)
    (index : Json) (table : String) : Except String α := do
  let i ← relativeUniversalDagReadNat index
  let some value := entries[i]? | throw s!"DAG reference is outside the {table} table"
  return value

private def relativeUniversalDagBinderTag : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

private def relativeUniversalDagReadBinder (j : Json) : Except String BinderInfo := do
  match ← j.getStr? with
  | "default" => return .default
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instImplicit" => return .instImplicit
  | _ => throw "DAG binder annotation is unknown"

private structure RelativeUniversalDagDecoded where
  strings : Array String := #[]
  names : Array Name := #[]
  levels : Array Level := #[]
  exprs : Array Expr := #[]

private def relativeUniversalDagDecodeName (s : RelativeUniversalDagDecoded)
    (value : Json) : Except String Name := do
  let tag ← (← value.getObjVal? "tag").getStr?
  match tag with
  | "anonymous" =>
    relativeUniversalDagFields value #["tag"]
    return .anonymous
  | "str" =>
    relativeUniversalDagFields value #["tag", "parent", "string"]
    let parent ← relativeUniversalDagLookup s.names (← value.getObjVal? "parent") "name"
    let text ← relativeUniversalDagLookup s.strings (← value.getObjVal? "string") "string"
    return .str parent text
  | "num" =>
    relativeUniversalDagFields value #["tag", "parent", "number"]
    let parent ← relativeUniversalDagLookup s.names (← value.getObjVal? "parent") "name"
    let number ← relativeUniversalDagReadNat (← value.getObjVal? "number")
    return .num parent number
  | _ => throw "DAG Name constructor is unknown"

private def relativeUniversalDagDecodeLevel (s : RelativeUniversalDagDecoded)
    (value : Json) : Except String Level := do
  let tag ← (← value.getObjVal? "tag").getStr?
  match tag with
  | "zero" =>
    relativeUniversalDagFields value #["tag"]
    return .zero
  | "succ" =>
    relativeUniversalDagFields value #["tag", "level"]
    let level ← relativeUniversalDagLookup s.levels (← value.getObjVal? "level") "level"
    return .succ level
  | "max" =>
    relativeUniversalDagFields value #["tag", "left", "right"]
    let left ← relativeUniversalDagLookup s.levels (← value.getObjVal? "left") "level"
    let right ← relativeUniversalDagLookup s.levels (← value.getObjVal? "right") "level"
    return .max left right
  | "imax" =>
    relativeUniversalDagFields value #["tag", "left", "right"]
    let left ← relativeUniversalDagLookup s.levels (← value.getObjVal? "left") "level"
    let right ← relativeUniversalDagLookup s.levels (← value.getObjVal? "right") "level"
    return .imax left right
  | "param" =>
    relativeUniversalDagFields value #["tag", "name"]
    let name ← relativeUniversalDagLookup s.names (← value.getObjVal? "name") "name"
    return .param name
  | "mvar" =>
    relativeUniversalDagFields value #["tag", "name"]
    let name ← relativeUniversalDagLookup s.names (← value.getObjVal? "name") "name"
    return .mvar ⟨name⟩
  | _ => throw "DAG Level constructor is unknown"

private def relativeUniversalDagDecodeExpr (s : RelativeUniversalDagDecoded)
    (value : Json) : Except String Expr := do
  let tag ← (← value.getObjVal? "tag").getStr?
  match tag with
  | "bvar" =>
    relativeUniversalDagFields value #["tag", "index"]
    return .bvar (← relativeUniversalDagReadNat (← value.getObjVal? "index"))
  | "fvar" =>
    relativeUniversalDagFields value #["tag", "name"]
    let name ← relativeUniversalDagLookup s.names (← value.getObjVal? "name") "name"
    return .fvar ⟨name⟩
  | "mvar" =>
    relativeUniversalDagFields value #["tag", "name"]
    let name ← relativeUniversalDagLookup s.names (← value.getObjVal? "name") "name"
    return .mvar ⟨name⟩
  | "sort" =>
    relativeUniversalDagFields value #["tag", "level"]
    return .sort (← relativeUniversalDagLookup s.levels (← value.getObjVal? "level") "level")
  | "const" =>
    relativeUniversalDagFields value #["tag", "name", "levels"]
    let name ← relativeUniversalDagLookup s.names (← value.getObjVal? "name") "name"
    let encodedLevels ← (← value.getObjVal? "levels").getArr?
    let levels ← encodedLevels.mapM fun item => relativeUniversalDagLookup s.levels item "level"
    return .const name levels.toList
  | "app" =>
    relativeUniversalDagFields value #["tag", "fn", "arg"]
    let fn ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "fn") "expr"
    let arg ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "arg") "expr"
    return .app fn arg
  | "lam" =>
    relativeUniversalDagFields value #["tag", "name", "domain", "body", "binder"]
    let name ← relativeUniversalDagLookup s.names (← value.getObjVal? "name") "name"
    let domain ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "domain") "expr"
    let body ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "body") "expr"
    let binder ← relativeUniversalDagReadBinder (← value.getObjVal? "binder")
    return .lam name domain body binder
  | "forallE" =>
    relativeUniversalDagFields value #["tag", "name", "domain", "body", "binder"]
    let name ← relativeUniversalDagLookup s.names (← value.getObjVal? "name") "name"
    let domain ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "domain") "expr"
    let body ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "body") "expr"
    let binder ← relativeUniversalDagReadBinder (← value.getObjVal? "binder")
    return .forallE name domain body binder
  | "letE" =>
    relativeUniversalDagFields value #["tag", "name", "type", "value", "body", "nondep"]
    let name ← relativeUniversalDagLookup s.names (← value.getObjVal? "name") "name"
    let type ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "type") "expr"
    let val ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "value") "expr"
    let body ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "body") "expr"
    let nondep ← (← value.getObjVal? "nondep").getBool?
    return .letE name type val body nondep
  | "natVal" =>
    relativeUniversalDagFields value #["tag", "value"]
    return .lit (.natVal (← relativeUniversalDagReadNat (← value.getObjVal? "value")))
  | "strVal" =>
    relativeUniversalDagFields value #["tag", "string"]
    return .lit (.strVal (← relativeUniversalDagLookup s.strings
      (← value.getObjVal? "string") "string"))
  | "mdata" => throw "DAG metadata is forbidden, including empty metadata"
  | "proj" =>
    relativeUniversalDagFields value #["tag", "name", "index", "struct"]
    let name ← relativeUniversalDagLookup s.names (← value.getObjVal? "name") "name"
    let index ← relativeUniversalDagReadNat (← value.getObjVal? "index")
    let struct ← relativeUniversalDagLookup s.exprs (← value.getObjVal? "struct") "expr"
    return .proj name index struct
  | _ => throw "DAG Expr constructor is unknown"

private def relativeUniversalDagDecodeNode (payload : Nat)
    (s : RelativeUniversalDagDecoded) (row : Json) :
    Except String RelativeUniversalDagDecoded := do
  relativeUniversalDagFields row #["schema", "payload", "table", "id", "value"]
  unless (← (← row.getObjVal? "schema").getStr?) == relativeUniversalDagSchema do
    throw "DAG schema does not match"
  unless (← relativeUniversalDagReadNat (← row.getObjVal? "payload")) == payload do
    throw "DAG payload identifier does not match"
  let table ← (← row.getObjVal? "table").getStr?
  let id ← relativeUniversalDagReadNat (← row.getObjVal? "id")
  let value ← row.getObjVal? "value"
  match table with
  | "string" =>
    unless id == s.strings.size do throw "DAG string ID is not the next unused ID"
    let text ← value.getStr?
    return { s with strings := s.strings.push text }
  | "name" =>
    unless id == s.names.size do throw "DAG name ID is not the next unused ID"
    let name ← relativeUniversalDagDecodeName s value
    return { s with names := s.names.push name }
  | "level" =>
    unless id == s.levels.size do throw "DAG level ID is not the next unused ID"
    let level ← relativeUniversalDagDecodeLevel s value
    return { s with levels := s.levels.push level }
  | "expr" =>
    unless id == s.exprs.size do throw "DAG expression ID is not the next unused ID"
    let expr ← relativeUniversalDagDecodeExpr s value
    return { s with exprs := s.exprs.push expr }
  | _ => throw "DAG table is unknown"

private structure RelativeUniversalDagRoot where
  owner : Name
  declaration : Name
  levelParams : List Name
  expr : Expr

private def relativeUniversalDagDecodeRoot (payload : Nat) (role : RelativeUniversalDagRole)
    (s : RelativeUniversalDagDecoded) (row : Json) :
    Except String RelativeUniversalDagRoot := do
  relativeUniversalDagFields row
    #["schema", "payload", "role", "owner", "declaration", "level_params",
      "root", "counts", "metadata_free", "roundtrip"]
  unless (← (← row.getObjVal? "schema").getStr?) == relativeUniversalDagSchema do
    throw "DAG root schema does not match"
  unless (← relativeUniversalDagReadNat (← row.getObjVal? "payload")) == payload do
    throw "DAG root payload identifier does not match"
  unless (← (← row.getObjVal? "role").getStr?) == relativeUniversalDagRoleTag role do
    throw "DAG root has the wrong payload role"
  unless (← (← row.getObjVal? "metadata_free").getBool?) do
    throw "DAG root lacks its metadata-free check"
  unless (← (← row.getObjVal? "roundtrip").getStr?) == "Expr.equal" do
    throw "DAG root has the wrong structural roundtrip check"
  let counts ← row.getObjVal? "counts"
  relativeUniversalDagFields counts #["string", "name", "level", "expr"]
  for (table, size) in #[("string", s.strings.size), ("name", s.names.size),
      ("level", s.levels.size), ("expr", s.exprs.size)] do
    unless (← relativeUniversalDagReadNat (← counts.getObjVal? table)) == size do
      throw "DAG completed table count does not match"
  let owner ← relativeUniversalDagLookup s.names (← row.getObjVal? "owner") "name"
  let declaration ← relativeUniversalDagLookup s.names (← row.getObjVal? "declaration") "name"
  let encodedParams ← (← row.getObjVal? "level_params").getArr?
  let levelParams ← encodedParams.mapM fun item => relativeUniversalDagLookup s.names item "name"
  let expr ← relativeUniversalDagLookup s.exprs (← row.getObjVal? "root") "expr"
  return { owner, declaration, levelParams := levelParams.toList, expr }

private def relativeUniversalDagChildren (e : Expr) :
    Except String (Array (String × Expr)) :=
  match e with
  | .bvar _ => pure #[]
  | .fvar _ => pure #[]
  | .mvar _ => pure #[]
  | .sort _ => pure #[]
  | .const _ _ => pure #[]
  | .app fn arg => pure #[("fn", fn), ("arg", arg)]
  | .lam _ domain body _ => pure #[("domain", domain), ("body", body)]
  | .forallE _ domain body _ => pure #[("domain", domain), ("body", body)]
  | .letE _ type value body _ => pure #[("type", type), ("value", value), ("body", body)]
  | .lit _ => pure #[]
  | .mdata _ _ => throw "metadata constructor is forbidden"
  | .proj _ _ struct => pure #[("struct", struct)]

private def relativeUniversalDagRequireMetadataFree (name : Name) (root : Expr) :
    CommandElabM Unit := do
  let mut checked : ExprStructMap Unit := {}
  let mut pending : Array (Expr × Bool × List String) := #[(root, false, [])]
  while !pending.isEmpty do
    let (e, exiting, path) := pending.back!
    pending := pending.pop
    -- The explicit metadata case is checked before consulting the certified cache.
    let children ← match relativeUniversalDagChildren e with
      | .ok children => pure children
      | .error message => do
        let fieldPath := String.intercalate "." path.reverse
        throwError "DAG required type {name}: {message} at {fieldPath}"
    if exiting then
      checked := checked.insert ⟨e⟩ ()
    else if (checked.get? ⟨e⟩).isNone then
      pending := pending.push (e, true, path)
      for (field, child) in children.reverse do
        pending := pending.push (child, false, field :: path)

private structure RelativeUniversalDagState where
  payload : Nat
  stringIds : Std.HashMap String Nat := {}
  nameIds : Std.HashMap Name Nat := {}
  levelIds : Std.HashMap Level Nat := {}
  exprIds : ExprStructMap Nat := {}
  decoded : RelativeUniversalDagDecoded := {}

private abbrev RelativeUniversalDagM := StateRefT RelativeUniversalDagState CommandElabM

private def relativeUniversalDagEmitString (tag : String) (serialized : String) :
    CommandElabM Unit := do
  liftIO do
    let out ← IO.getStderr
    out.putStrLn ("RELATIVE_CONTINUATION_UNIVERSAL_" ++ tag ++ " " ++ serialized)
    out.flush

private def relativeUniversalDagEmitNode (table : String) (id : Nat) (value : Json) :
    RelativeUniversalDagM Unit := do
  let s ← get
  let row := Json.mkObj [
    ("schema", .str relativeUniversalDagSchema),
    ("payload", relativeUniversalDagNat s.payload),
    ("table", .str table), ("id", relativeUniversalDagNat id), ("value", value)]
  let serialized := row.compress
  let parsed ← match Json.parse serialized with
    | .ok parsed => pure parsed
    | .error message => throwError "DAG serialized node JSON failed to parse: {message}"
  let decoded ← match relativeUniversalDagDecodeNode s.payload s.decoded parsed with
    | .ok decoded => pure decoded
    | .error message => throwError "DAG serialized node failed to decode: {message}"
  modify fun current => { current with decoded }
  liftM <| relativeUniversalDagEmitString "DAG_NODE" serialized

private def relativeUniversalDagInternString (text : String) : RelativeUniversalDagM Nat := do
  let s ← get
  match s.stringIds.get? text with
  | some id => return id
  | none =>
    let id := s.decoded.strings.size
    relativeUniversalDagEmitNode "string" id (.str text)
    modify fun current => { current with stringIds := current.stringIds.insert text id }
    return id

private def relativeUniversalDagNameId (name : Name) : RelativeUniversalDagM Nat := do
  let some id := (← get).nameIds.get? name
    | throwError "DAG encoder name dependency was not emitted"
  return id

private def relativeUniversalDagLevelId (level : Level) : RelativeUniversalDagM Nat := do
  let some id := (← get).levelIds.get? level
    | throwError "DAG encoder level dependency was not emitted"
  return id

private def relativeUniversalDagExprId (expr : Expr) : RelativeUniversalDagM Nat := do
  let some id := (← get).exprIds.get? ⟨expr⟩
    | throwError "DAG encoder expression dependency was not emitted"
  return id

private def relativeUniversalDagInternName (name : Name) : RelativeUniversalDagM Nat := do
  let mut pending : Array Name := #[]
  let mut current := name
  let mut done := false
  while !done do
    if ((← get).nameIds.get? current).isSome then
      done := true
    else
      pending := pending.push current
      match current with
      | .anonymous => done := true
      | .str parent _ => current := parent
      | .num parent _ => current := parent
  for entry in pending.reverse do
    let value ← match entry with
      | .anonymous => pure <| Json.mkObj [("tag", .str "anonymous")]
      | .str parent text => do
        let parentId ← relativeUniversalDagNameId parent
        let stringId ← relativeUniversalDagInternString text
        pure <| Json.mkObj [("tag", .str "str"),
          ("parent", relativeUniversalDagNat parentId), ("string", relativeUniversalDagNat stringId)]
      | .num parent number => do
        let parentId ← relativeUniversalDagNameId parent
        pure <| Json.mkObj [("tag", .str "num"),
          ("parent", relativeUniversalDagNat parentId), ("number", relativeUniversalDagNat number)]
    let id := (← get).decoded.names.size
    relativeUniversalDagEmitNode "name" id value
    modify fun s => { s with nameIds := s.nameIds.insert entry id }
  relativeUniversalDagNameId name

private def relativeUniversalDagInternLevel (root : Level) : RelativeUniversalDagM Nat := do
  let mut pending : Array (Level × Bool) := #[(root, false)]
  while !pending.isEmpty do
    let (level, exiting) := pending.back!
    pending := pending.pop
    if ((← get).levelIds.get? level).isNone then
      if exiting then
        let value ← match level with
          | .zero => pure <| Json.mkObj [("tag", .str "zero")]
          | .succ child => do
            let childId ← relativeUniversalDagLevelId child
            pure <| Json.mkObj [("tag", .str "succ"), ("level", relativeUniversalDagNat childId)]
          | .max left right => do
            let leftId ← relativeUniversalDagLevelId left
            let rightId ← relativeUniversalDagLevelId right
            pure <| Json.mkObj [("tag", .str "max"), ("left", relativeUniversalDagNat leftId),
              ("right", relativeUniversalDagNat rightId)]
          | .imax left right => do
            let leftId ← relativeUniversalDagLevelId left
            let rightId ← relativeUniversalDagLevelId right
            pure <| Json.mkObj [("tag", .str "imax"), ("left", relativeUniversalDagNat leftId),
              ("right", relativeUniversalDagNat rightId)]
          | .param name => do
            let nameId ← relativeUniversalDagInternName name
            pure <| Json.mkObj [("tag", .str "param"), ("name", relativeUniversalDagNat nameId)]
          | .mvar id => do
            let nameId ← relativeUniversalDagInternName id.name
            pure <| Json.mkObj [("tag", .str "mvar"), ("name", relativeUniversalDagNat nameId)]
        let id := (← get).decoded.levels.size
        relativeUniversalDagEmitNode "level" id value
        modify fun s => { s with levelIds := s.levelIds.insert level id }
      else
        pending := pending.push (level, true)
        match level with
        | .zero => pure ()
        | .succ child => pending := pending.push (child, false)
        | .max left right =>
          pending := (pending.push (right, false)).push (left, false)
        | .imax left right =>
          pending := (pending.push (right, false)).push (left, false)
        | .param _ => pure ()
        | .mvar _ => pure ()
  relativeUniversalDagLevelId root

private def relativeUniversalDagEncodeExprNode (e : Expr) : RelativeUniversalDagM Json := do
  match e with
  | .bvar index =>
    return Json.mkObj [("tag", .str "bvar"), ("index", relativeUniversalDagNat index)]
  | .fvar id =>
    let name ← relativeUniversalDagInternName id.name
    return Json.mkObj [("tag", .str "fvar"), ("name", relativeUniversalDagNat name)]
  | .mvar id =>
    let name ← relativeUniversalDagInternName id.name
    return Json.mkObj [("tag", .str "mvar"), ("name", relativeUniversalDagNat name)]
  | .sort level =>
    let id ← relativeUniversalDagInternLevel level
    return Json.mkObj [("tag", .str "sort"), ("level", relativeUniversalDagNat id)]
  | .const name levels =>
    let nameId ← relativeUniversalDagInternName name
    let levelIds ← levels.mapM relativeUniversalDagInternLevel
    return Json.mkObj [("tag", .str "const"), ("name", relativeUniversalDagNat nameId),
      ("levels", .arr (levelIds.toArray.map relativeUniversalDagNat))]
  | .app fn arg =>
    let fnId ← relativeUniversalDagExprId fn
    let argId ← relativeUniversalDagExprId arg
    return Json.mkObj [("tag", .str "app"), ("fn", relativeUniversalDagNat fnId),
      ("arg", relativeUniversalDagNat argId)]
  | .lam name domain body binder =>
    let nameId ← relativeUniversalDagInternName name
    let domainId ← relativeUniversalDagExprId domain
    let bodyId ← relativeUniversalDagExprId body
    return Json.mkObj [("tag", .str "lam"), ("name", relativeUniversalDagNat nameId),
      ("domain", relativeUniversalDagNat domainId), ("body", relativeUniversalDagNat bodyId),
      ("binder", .str (relativeUniversalDagBinderTag binder))]
  | .forallE name domain body binder =>
    let nameId ← relativeUniversalDagInternName name
    let domainId ← relativeUniversalDagExprId domain
    let bodyId ← relativeUniversalDagExprId body
    return Json.mkObj [("tag", .str "forallE"), ("name", relativeUniversalDagNat nameId),
      ("domain", relativeUniversalDagNat domainId), ("body", relativeUniversalDagNat bodyId),
      ("binder", .str (relativeUniversalDagBinderTag binder))]
  | .letE name type value body nondep =>
    let nameId ← relativeUniversalDagInternName name
    let typeId ← relativeUniversalDagExprId type
    let valueId ← relativeUniversalDagExprId value
    let bodyId ← relativeUniversalDagExprId body
    return Json.mkObj [("tag", .str "letE"), ("name", relativeUniversalDagNat nameId),
      ("type", relativeUniversalDagNat typeId), ("value", relativeUniversalDagNat valueId),
      ("body", relativeUniversalDagNat bodyId), ("nondep", .bool nondep)]
  | .lit (.natVal value) =>
    return Json.mkObj [("tag", .str "natVal"), ("value", relativeUniversalDagNat value)]
  | .lit (.strVal text) =>
    let stringId ← relativeUniversalDagInternString text
    return Json.mkObj [("tag", .str "strVal"), ("string", relativeUniversalDagNat stringId)]
  | .mdata _ _ => throwError "DAG encoder refuses metadata, including an empty map"
  | .proj name index struct =>
    let nameId ← relativeUniversalDagInternName name
    let structId ← relativeUniversalDagExprId struct
    return Json.mkObj [("tag", .str "proj"), ("name", relativeUniversalDagNat nameId),
      ("index", relativeUniversalDagNat index), ("struct", relativeUniversalDagNat structId)]

private def relativeUniversalDagInternExpr (root : Expr) : RelativeUniversalDagM Nat := do
  let mut pending : Array (Expr × Bool) := #[(root, false)]
  while !pending.isEmpty do
    let (e, exiting) := pending.back!
    pending := pending.pop
    let children ← match relativeUniversalDagChildren e with
      | .ok children => pure children
      | .error message => throwError "DAG encoder refuses an expression: {message}"
    if ((← get).exprIds.get? ⟨e⟩).isNone then
      if exiting then
        let value ← relativeUniversalDagEncodeExprNode e
        let id := (← get).decoded.exprs.size
        relativeUniversalDagEmitNode "expr" id value
        modify fun s => { s with exprIds := s.exprIds.insert ⟨e⟩ id }
      else
        pending := pending.push (e, true)
        for (_, child) in children.reverse do
          pending := pending.push (child, false)
  relativeUniversalDagExprId root

private def relativeUniversalDagPayload (payload : Nat) (role : RelativeUniversalDagRole)
    (owner name : Name)
    (levelParams : List Name) (original : Expr) : CommandElabM Json := do
  relativeUniversalAuditEmit "PHASE" (Json.mkObj [
    ("phase", .str "metadata_free_check"), ("module", .str owner.toString),
    ("name", .str name.toString)])
  relativeUniversalDagRequireMetadataFree name original
  relativeUniversalAuditEmit "PHASE" (Json.mkObj [
    ("phase", .str "dag_encoding"), ("module", .str owner.toString),
    ("name", .str name.toString)])
  let action : RelativeUniversalDagM Json := do
    let ownerId ← relativeUniversalDagInternName owner
    let nameId ← relativeUniversalDagInternName name
    let parameterIds ← levelParams.mapM relativeUniversalDagInternName
    let rootId ← relativeUniversalDagInternExpr original
    let s ← get
    let descriptor := Json.mkObj [
      ("schema", .str relativeUniversalDagSchema), ("payload", relativeUniversalDagNat payload),
      ("role", .str (relativeUniversalDagRoleTag role)), ("owner", relativeUniversalDagNat ownerId),
      ("declaration", relativeUniversalDagNat nameId),
      ("level_params", .arr (parameterIds.toArray.map relativeUniversalDagNat)),
      ("root", relativeUniversalDagNat rootId),
      ("counts", Json.mkObj [("string", relativeUniversalDagNat s.decoded.strings.size),
        ("name", relativeUniversalDagNat s.decoded.names.size),
        ("level", relativeUniversalDagNat s.decoded.levels.size),
        ("expr", relativeUniversalDagNat s.decoded.exprs.size)]),
      ("metadata_free", .bool true), ("roundtrip", .str "Expr.equal")]
    let serialized := descriptor.compress
    let parsed ← match Json.parse serialized with
      | .ok parsed => pure parsed
      | .error message => throwError "DAG root JSON failed to parse: {message}"
    let decoded ← match relativeUniversalDagDecodeRoot payload role s.decoded parsed with
      | .ok decoded => pure decoded
      | .error message => throwError "DAG root failed to decode: {message}"
    unless decoded.owner == owner && decoded.declaration == name &&
        decoded.levelParams == levelParams do
      throwError "DAG required-type provenance does not roundtrip for {name}"
    liftM <| relativeUniversalAuditEmit "PHASE" (Json.mkObj [
      ("phase", .str "dag_roundtrip"), ("module", .str owner.toString),
      ("name", .str name.toString)])
    unless Expr.equal decoded.expr original do
      throwError "DAG required type does not structurally roundtrip for {name}"
    liftM <| relativeUniversalDagEmitString "DAG_ROOT" serialized
    return parsed
  let (descriptor, _) ← action.run { payload }
  return descriptor

-- This preceding command changes the runner's incoming capture option. Standard
-- output is always buffered per command; uncaptured standard error reaches the
-- unchanged strict checker's combined output log immediately.
set_option stderrAsMessages false

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.translatedDirectionSupport, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.isCompact_translatedDirectionSupport, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.translatedDirectionSupport_subset_strip, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.mem_translatedDirectionSupport_of_core, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.effectiveDirection_eq_zero_off_support, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.exists_effectiveHamiltonianDirection_mem_closure_range, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative, #[
      (`JainFirst.Unconditional.RelativeContinuationUniversal.fderiv_apply_of_affine_line, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.translatedData_parameter_line, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.translatedData_residual_parameter_line, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.fderiv_neckGauge_relativeDirection, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.differentiableAt_neckGaugeResidual_of_coefficients, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.parameterBlock_relative_readout, "theorem"),
      (`JainFirst.Unconditional.RelativeContinuationUniversal.parameterBlock_relative_readout_of_spatialCoefficients, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_relativeContinuation_derivative, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_joint_of_relative, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_joint_fderiv_of_relative, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.Section, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.moving_section_surjective_of_fredholm, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.Actual, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.retained_moving_section_surjective_of_fredholm, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.isFredholm_of_coprod_finiteDimensional, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.retained_moving_section_surjective_of_geometricFredholm, "theorem")]),
    (`JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket, "inductive"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.sectionMap, "definition"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.section_onto_of_geometricFredholm, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.exists_retained_coefficientPacket_native_and_conditionalOnto, "theorem")])]
  unless scopes.size == 7 do
    throwError "Relative continuation universal audit must cover exactly 7 implementation origins"
  let supplementalTypes : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.mk,
      `JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients, "constructor")]
  let definitionBodies : Array (Name × Name) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.sectionMap,
      `JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients)]
  unless supplementalTypes.size == 1 && definitionBodies.size == 1 do
    throwError "Relative continuation universal audit must require exactly one supplemental type and one definition body"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners := scopes.map Prod.fst
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  relativeUniversalAuditEmit "PHASE" (Json.mkObj [("phase", toJson "inventory")])
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets
  relativeUniversalAuditEmit "PHASE" (Json.mkObj [("phase", toJson "inventory_complete")])
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.RelativeContinuationUniversal." then
      unless owners.contains imp.module do
        throwError m!"Imported relative continuation universal source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  let mut serializedRequiredTypes := 0
  let mut serializedSupplementalTypes := 0
  let mut serializedDefinitionBodies := 0
  let mut serializedPayloads := 0
  for (owner, required) in scopes do
    if required.isEmpty then
      throwError m!"Incomplete relative continuation universal public-head inventory: {owner}"
    if checkedOwners.contains owner then
      throwError m!"Repeated relative continuation universal origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing relative continuation universal implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Relative continuation universal origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Relative continuation universal origin must be a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty relative continuation universal actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated relative continuation universal required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported relative continuation universal public head: {name}"
      if isPrivateName name then
        throwError m!"Required relative continuation universal head is private: {name}"
      unless names.contains name do
        throwError m!"Required relative continuation universal head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing relative continuation universal declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating relative continuation universal declaration info: {name}"
      relativeUniversalAuditEmit "PHASE" (Json.mkObj [
        ("phase", toJson "axioms"),
        ("module", toJson owner.toString),
        ("name", toJson name.toString)])
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive relative continuation universal axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      if requiredNames.contains name then
        relativeUniversalAuditEmit "PHASE" (Json.mkObj [
          ("phase", toJson "kernel_type"),
          ("module", toJson owner.toString),
          ("name", toJson name.toString)])
      let requiredType ←
        if requiredNames.contains name then
          relativeUniversalDagPayload serializedPayloads .requiredType
            owner name info.levelParams info.type
        else pure Json.null
      if requiredNames.contains name then
        serializedRequiredTypes := serializedRequiredTypes + 1
        serializedPayloads := serializedPayloads + 1
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", requiredType),
        ("axioms", toJson (axioms.map Name.toString))]
      relativeUniversalAuditEmit "AXIOMS" row
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    relativeUniversalAuditEmit "ORIGIN" originSummary
  unless checkedPublic.size == 24 do
    throwError "Relative continuation universal audit must cover exactly 24 required public heads"
  let mut checkedSupplementalTypes : Array Name := #[]
  for (name, owner, expectedKind) in supplementalTypes do
    if checkedSupplementalTypes.contains name then
      throwError m!"Repeated relative continuation universal supplemental type: {name}"
    if checkedPublic.contains name then
      throwError m!"Supplemental relative continuation universal type duplicates a required head: {name}"
    unless checkedOwners.contains owner do
      throwError m!"Supplemental relative continuation universal type has an unchecked owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported relative continuation universal supplemental type: {name}"
    if isPrivateName name then
      throwError m!"Supplemental relative continuation universal type is private: {name}"
    unless (namesByOrigin.getD owner #[]).contains name do
      throwError m!"Supplemental relative continuation universal type has the wrong actual owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing relative continuation universal supplemental declaration info: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Wrong supplemental declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Relative continuation universal supplemental type is open: {name}"
    relativeUniversalAuditEmit "PHASE" (Json.mkObj [
      ("phase", toJson "supplemental_type"),
      ("module", toJson owner.toString),
      ("name", toJson name.toString)])
    let supplementalType ← relativeUniversalDagPayload serializedPayloads .supplementalType
      owner name info.levelParams info.type
    serializedSupplementalTypes := serializedSupplementalTypes + 1
    serializedPayloads := serializedPayloads + 1
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson false),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type", supplementalType)]
    relativeUniversalAuditEmit "SUPPLEMENTAL_TYPE" row
    checkedSupplementalTypes := checkedSupplementalTypes.push name
  let mut checkedDefinitionBodies : Array Name := #[]
  for (name, owner) in definitionBodies do
    if checkedDefinitionBodies.contains name then
      throwError m!"Repeated relative continuation universal definition body: {name}"
    unless checkedPublic.contains name do
      throwError m!"Expanded relative continuation universal definition lacks a checked required head: {name}"
    unless checkedOwners.contains owner do
      throwError m!"Expanded relative continuation universal definition has an unchecked owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported relative continuation universal definition body: {name}"
    if isPrivateName name then
      throwError m!"Expanded relative continuation universal definition is private: {name}"
    unless (namesByOrigin.getD owner #[]).contains name do
      throwError m!"Expanded relative continuation universal definition has the wrong actual owner: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing relative continuation universal definition declaration info: {name}"
    let body ← match info with
      | .defnInfo d => pure d.value
      | _ => throwError m!"Expanded relative continuation universal head is not a definition: {name}"
    if body.hasMVar || body.hasFVar || body.hasLooseBVars then
      throwError m!"Relative continuation universal definition body is open: {name}"
    relativeUniversalAuditEmit "PHASE" (Json.mkObj [
      ("phase", toJson "definition_body"),
      ("module", toJson owner.toString),
      ("name", toJson name.toString)])
    let definitionBody ← relativeUniversalDagPayload serializedPayloads .definitionBody
      owner name info.levelParams body
    serializedDefinitionBodies := serializedDefinitionBodies + 1
    serializedPayloads := serializedPayloads + 1
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson true),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("body", definitionBody)]
    relativeUniversalAuditEmit "DEFINITION_BODY" row
    checkedDefinitionBodies := checkedDefinitionBodies.push name
  unless checkedSupplementalTypes.size == 1 && checkedDefinitionBodies.size == 1 do
    throwError "Relative continuation universal audit did not emit its mandatory supplemental type and definition body"
  unless serializedRequiredTypes == checkedPublic.size &&
      serializedSupplementalTypes == checkedSupplementalTypes.size &&
      serializedDefinitionBodies == checkedDefinitionBodies.size &&
      serializedPayloads == serializedRequiredTypes + serializedSupplementalTypes +
        serializedDefinitionBodies && serializedPayloads == 26 do
    throwError "Relative continuation universal role-specific DAG payload coverage is incomplete"
  let summary := Json.mkObj [
    ("expression_schema", .str relativeUniversalDagSchema),
    ("serialized_required_types", toJson serializedRequiredTypes),
    ("serialized_supplemental_types", toJson serializedSupplementalTypes),
    ("serialized_definition_bodies", toJson serializedDefinitionBodies),
    ("serialized_payloads", toJson serializedPayloads),
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("supplemental_types", toJson checkedSupplementalTypes.size),
    ("definition_bodies", toJson checkedDefinitionBodies.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  relativeUniversalAuditEmit "SUMMARY" summary

