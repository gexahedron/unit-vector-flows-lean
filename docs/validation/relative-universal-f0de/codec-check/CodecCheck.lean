module

import Lean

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
  "relative-universal-kernel-expr-dag-metadata-free-v1"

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

private def relativeUniversalDagDecodeRoot (payload : Nat)
    (s : RelativeUniversalDagDecoded) (row : Json) :
    Except String RelativeUniversalDagRoot := do
  relativeUniversalDagFields row
    #["schema", "payload", "role", "owner", "declaration", "level_params",
      "root", "counts", "metadata_free", "roundtrip"]
  unless (← (← row.getObjVal? "schema").getStr?) == relativeUniversalDagSchema do
    throw "DAG root schema does not match"
  unless (← relativeUniversalDagReadNat (← row.getObjVal? "payload")) == payload do
    throw "DAG root payload identifier does not match"
  unless (← (← row.getObjVal? "role").getStr?) == "required_type" do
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

private def relativeUniversalDagRequiredType (payload : Nat) (owner name : Name)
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
      ("role", .str "required_type"), ("owner", relativeUniversalDagNat ownerId),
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
    let decoded ← match relativeUniversalDagDecodeRoot payload s.decoded parsed with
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


/- CODEC DIAGNOSTIC ONLY.
This file tests a byte-exact extraction of the inactive codec helper against
Lean's standard library. Fixtures are Expr datatype values and need not be
well-typed terms. No JainFirst declaration, proof, audit or milestone is accepted. -/

-- This is a preceding standalone command so stderr is not captured as messages.
set_option stderrAsMessages false

private def codecTakeExcept {α : Type} (value : Except String α) : CommandElabM α := do
  match value with
  | .ok result => return result
  | .error message => throwError "Codec fixture decoding failed: {message}"

private def codecForest (items : Array Expr) : Expr :=
  items.foldl (fun fn arg => Expr.app fn arg)
    (Expr.const (Name.str .anonymous "codecForestHead") [])

private def codecExpectMetadataRejection (payload : Nat) (label : String)
    (expr : Expr) : CommandElabM Unit := do
  let owner := Name.str .anonymous "CodecDiagnostic"
  let name := Name.str .anonymous "codecMetadataProbe"
  let failure : Option String ←
    try
      discard <| relativeUniversalDagRequiredType payload owner name [] expr
      pure none
    catch exception =>
      pure (some (← exception.toMessageData.toString))
  match failure with
  | none => throwError "Codec fixture {label} unexpectedly accepted metadata"
  | some message =>
    unless message.startsWith
        "DAG required type codecMetadataProbe: metadata constructor is forbidden at" do
      throwError "Codec fixture {label} failed for an unexpected reason: {message}"

private def codecExpectDecoderMetadataRejection : CommandElabM Unit := do
  let result := relativeUniversalDagDecodeExpr {}
    (Json.mkObj [("tag", .str "mdata")])
  match result with
  | .ok _ => throwError "Codec decoder unexpectedly accepted the metadata tag"
  | .error message =>
    unless message == "DAG metadata is forbidden, including empty metadata" do
      throwError "Codec decoder metadata fixture failed for an unexpected reason: {message}"

run_cmd do
  let owner := Name.str .anonymous "CodecDiagnostic"
  let rootName := Name.str .anonymous "CodecFixture"
  let uName := Name.str rootName "u"
  let vName := Name.str rootName "v"
  let u : Level := .param uName
  let v : Level := .param vName
  let universes : List Level := [
    .zero, .succ .zero, u, v, .max u v, .max v u, .imax u v, .imax v u,
    .mvar ⟨Name.num rootName 17⟩]
  unless !((Level.max u v) == (Level.max v u)) &&
      !((Level.imax u v) == (Level.imax v u)) do
    throwError "Codec fixture lost the distinction between ordered universe constructors"

  let numericName := Name.num rootName 1
  let stringName := Name.str rootName "1"
  let dottedComponent := Name.str .anonymous "a.b"
  let nestedComponents := Name.str (Name.str .anonymous "a") "b"
  unless !(numericName == stringName) && !(dottedComponent == nestedComponents) do
    throwError "Codec fixture lost structural Name distinctions"

  let binderA := Name.str rootName "binderA"
  let binderB := Name.str rootName "binderB"
  let domain : Expr := .sort .zero
  let body : Expr := .bvar 0
  let lambdaA : Expr := .lam binderA domain body .default
  let lambdaB : Expr := .lam binderB domain body .default
  unless Expr.eqv lambdaA lambdaB && !(Expr.equal lambdaA lambdaB) do
    throwError "Codec fixture does not distinguish alpha equality from structural equality"
  let annotations : Array BinderInfo := #[.default, .implicit, .strictImplicit, .instImplicit]
  let mut binders : Array Expr := #[]
  for annotation in annotations do
    binders := binders.push (.lam binderA domain body annotation)
    binders := binders.push (.lam binderB domain body annotation)
    binders := binders.push (.forallE binderA domain body annotation)
    binders := binders.push (.forallE binderB domain body annotation)

  let letValue : Expr := .lit (.natVal 11)
  let dependentLet : Expr := .letE binderA domain letValue body false
  let nondependentLet : Expr := .letE binderA domain letValue body true
  unless !(Expr.equal dependentLet nondependentLet) do
    throwError "Codec fixture lost the let nondep flag"

  let huge : Nat := 2 ^ (100 : Nat) + 12345678901234567890
  let escaped := "quote=\"; slash=\\; newline=\n; tab=\t; Unicode=λ雪😀" ++
    String.singleton (Char.ofNat 0)
  let primitives : Array Expr := #[
    .bvar 2, .fvar ⟨Name.str rootName "free"⟩, .mvar ⟨Name.str rootName "meta"⟩,
    .sort (.succ .zero), .const rootName universes, .app lambdaA letValue,
    lambdaA, .forallE binderA domain body .implicit, dependentLet,
    .lit (.natVal 0), .lit (.strVal ""), .proj rootName 2 (.const rootName [])]
  let nameValues : Array Expr := #[
    .const Name.anonymous [], .const numericName [], .const stringName [],
    .const dottedComponent [], .const nestedComponents [],
    .const (Name.str rootName "λ雪\"\\") []]
  let orderedUniverses : Expr := .app (.const rootName universes)
    (.const rootName universes.reverse)

  let mut shared : Expr := .lit (.natVal 7)
  for _ in List.range 32 do
    shared := .app shared shared

  let fixtures : Array (String × List Name × Expr) := #[
    ("all_expr_constructors", [uName, vName], codecForest primitives),
    ("binder_names_and_annotations", [uName, vName], codecForest binders),
    ("let_nondep_flags", [], .app dependentLet nondependentLet),
    ("ordered_max_imax_and_const_levels", [uName, vName], orderedUniverses),
    ("numeric_string_and_component_names", [], codecForest nameValues),
    ("huge_nat_and_escaped_unicode", [],
      .app (.lit (.natVal huge)) (.lit (.strVal escaped))),
    ("shared_subexpressions", [], shared),
    ("ordered_universe_parameters", [vName, uName], .const rootName [u, v])]
  let mut passed : Array String := #[]
  let mut payload := 0
  for (label, parameters, expr) in fixtures do
    let name := Name.str rootName label
    let descriptor ← relativeUniversalDagRequiredType payload owner name parameters expr
    if label == "shared_subexpressions" then
      let count ← codecTakeExcept (do
        let counts ← descriptor.getObjVal? "counts"
        relativeUniversalDagReadNat (← counts.getObjVal? "expr"))
      unless count == 33 do
        throwError "Codec shared-DAG fixture emitted {count} nodes instead of exactly 33"
    passed := passed.push label
    payload := payload + 1

  let syntaxA : Syntax := .atom (.synthetic ⟨0⟩ ⟨1⟩ true) "x"
  let syntaxB : Syntax := .atom (.synthetic ⟨2⟩ ⟨3⟩ false) "x"
  unless syntaxA == syntaxB do
    throwError "Codec SourceInfo fixture no longer exhibits Syntax.structEq ambiguity"
  passed := passed.push "source_info_ambiguity_fixture"
  let metadataA : MData := { entries := [
    (Name.str .anonymous "syntax", DataValue.ofSyntax syntaxA)] }
  let metadataB : MData := { entries := [
    (Name.str .anonymous "syntax", DataValue.ofSyntax syntaxB)] }
  let clean : Expr := .lit (.natVal 19)
  let metadataFixtures : Array (String × Expr) := #[
    ("empty_metadata", .mdata {} clean),
    ("nested_metadata_after_shared_child", .app clean (.mdata {} clean)),
    ("source_info_metadata_a", .mdata metadataA clean),
    ("source_info_metadata_b", .mdata metadataB clean)]
  let mut rejected : Array String := #[]
  for (label, expr) in metadataFixtures do
    codecExpectMetadataRejection (1000 + rejected.size) label expr
    rejected := rejected.push label
  codecExpectDecoderMetadataRejection
  rejected := rejected.push "decoder_metadata_tag"

  unless passed.size == 9 && payload == 8 && rejected.size == 5 do
    throwError "Codec diagnostic fixture inventory is incomplete"
  let summary := Json.mkObj [
    ("codec_check_passed", .bool true),
    ("proof_acceptance", .bool false),
    ("schema", .str relativeUniversalDagSchema),
    ("diagnostic_schema", .str "relative-universal-codec-check-v1"),
    ("source_schema", .str relativeUniversalDagSchema),
    ("helper_sha256", .str "0cd76fa06ec996797f17897aad510e0b9d77d62851482f12303521c87a28bff9"),
    ("successful_fixtures", toJson passed),
    ("successful_fixture_count", toJson passed.size),
    ("successful_payload_count", toJson payload),
    ("rejected_fixtures", toJson rejected),
    ("rejected_fixture_count", toJson rejected.size)]
  liftIO do
    let out ← IO.getStderr
    out.putStrLn ("RELATIVE_UNIVERSAL_CODEC_CHECK_SUMMARY " ++ summary.compress)
    out.flush
