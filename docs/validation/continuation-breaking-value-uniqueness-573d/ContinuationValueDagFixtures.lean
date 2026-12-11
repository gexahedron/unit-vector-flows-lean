import Lean

open Lean Elab Command

/-! Complete raw expression serialization with exact object sharing.
Only expression-node interning is unsafe: Lean.PtrMap retains strong references
and compares object identity. It never uses alpha equivalence or hashes alone.
Every mathematical constructor field is serialized explicitly. Computed caches
are reproducible implementation data, not constructor arguments.
-/

private def continuationValueAuditName : Name → Json
  | .anonymous => Json.arr #[toJson "anonymous"]
  | .str p s => Json.arr #[toJson "str", continuationValueAuditName p, toJson s]
  | .num p n => Json.arr #[toJson "num", continuationValueAuditName p, toJson (toString n)]

private def continuationValueAuditLevel : Level → Json
  | .zero => Json.arr #[toJson "zero"]
  | .succ u => Json.arr #[toJson "succ", continuationValueAuditLevel u]
  | .max u v => Json.arr #[toJson "max", continuationValueAuditLevel u, continuationValueAuditLevel v]
  | .imax u v => Json.arr #[toJson "imax", continuationValueAuditLevel u, continuationValueAuditLevel v]
  | .param n => Json.arr #[toJson "param", continuationValueAuditName n]
  | .mvar id => Json.arr #[toJson "mvar", continuationValueAuditName id.name]

private def continuationValueAuditSubstring (s : Substring.Raw) : Json :=
  Json.arr #[toJson s.str, toJson (toString s.startPos.byteIdx), toJson (toString s.stopPos.byteIdx)]

private def continuationValueAuditSourceInfo : SourceInfo → Json
  | .none => Json.arr #[toJson "none"]
  | .synthetic p q c => Json.arr #[toJson "synthetic", toJson (toString p.byteIdx),
      toJson (toString q.byteIdx), toJson c]
  | .original l p t q => Json.arr #[toJson "original", continuationValueAuditSubstring l,
      toJson (toString p.byteIdx), continuationValueAuditSubstring t, toJson (toString q.byteIdx)]

private def continuationValueAuditPreresolved : Syntax.Preresolved → Json
  | .namespace n => Json.arr #[toJson "namespace", continuationValueAuditName n]
  | .decl n fs => Json.arr #[toJson "decl", continuationValueAuditName n, toJson fs]

private partial def continuationValueAuditSyntax : Syntax → Json
  | .missing => Json.arr #[toJson "missing"]
  | .node i k args => Json.arr #[toJson "node", continuationValueAuditSourceInfo i,
      continuationValueAuditName k, Json.arr (args.map continuationValueAuditSyntax)]
  | .atom i v => Json.arr #[toJson "atom", continuationValueAuditSourceInfo i, toJson v]
  | .ident i r v ps => Json.arr #[toJson "ident", continuationValueAuditSourceInfo i,
      continuationValueAuditSubstring r, continuationValueAuditName v,
      Json.arr (ps.toArray.map continuationValueAuditPreresolved)]

private def continuationValueAuditDataValue : DataValue → Json
  | .ofString s => Json.arr #[toJson "ofString", toJson s]
  | .ofBool b => Json.arr #[toJson "ofBool", toJson b]
  | .ofName n => Json.arr #[toJson "ofName", continuationValueAuditName n]
  | .ofNat n => Json.arr #[toJson "ofNat", toJson (toString n)]
  | .ofInt i => Json.arr #[toJson "ofInt", toJson (toString i)]
  | .ofSyntax s => Json.arr #[toJson "ofSyntax", continuationValueAuditSyntax s]

private def continuationValueAuditMetadata (d : MData) : Json :=
  Json.arr (d.entries.toArray.map fun (k, v) ↦
    Json.arr #[continuationValueAuditName k, continuationValueAuditDataValue v])

private def continuationValueAuditBinderInfo : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

/-- Stream postorder nodes. Every child reference is less than its parent id;
the memo holds the actual Expr object, so no pointer address is reused. -/
private unsafe def continuationValueAuditEmitExpr
    (output : IO.FS.Handle) (seen : IO.Ref (PtrMap Expr Nat)) (next : IO.Ref Nat)
    (e : Expr) : IO Nat := do
  if let some id := (← seen.get).find? e then
    return id
  let (tag, fields) ← match e with
    | .bvar i => pure ("bvar", [("index", toJson (toString i))])
    | .fvar id => pure ("fvar", [("name", continuationValueAuditName id.name)])
    | .mvar id => pure ("mvar", [("name", continuationValueAuditName id.name)])
    | .sort u => pure ("sort", [("level", continuationValueAuditLevel u)])
    | .const n us => pure ("const", [("name", continuationValueAuditName n),
        ("levels", Json.arr (us.toArray.map continuationValueAuditLevel))])
    | .app f a => do
      let fn ← continuationValueAuditEmitExpr output seen next f
      let arg ← continuationValueAuditEmitExpr output seen next a
      pure ("app", [("fn", toJson fn), ("arg", toJson arg)])
    | .lam n t b bi => do
      let ty ← continuationValueAuditEmitExpr output seen next t
      let body ← continuationValueAuditEmitExpr output seen next b
      pure ("lam", [("name", continuationValueAuditName n), ("type", toJson ty),
        ("body", toJson body), ("binder_info", continuationValueAuditBinderInfo bi)])
    | .forallE n t b bi => do
      let ty ← continuationValueAuditEmitExpr output seen next t
      let body ← continuationValueAuditEmitExpr output seen next b
      pure ("forallE", [("name", continuationValueAuditName n), ("type", toJson ty),
        ("body", toJson body), ("binder_info", continuationValueAuditBinderInfo bi)])
    | .letE n t v b nd => do
      let ty ← continuationValueAuditEmitExpr output seen next t
      let value ← continuationValueAuditEmitExpr output seen next v
      let body ← continuationValueAuditEmitExpr output seen next b
      pure ("letE", [("name", continuationValueAuditName n), ("type", toJson ty),
        ("value", toJson value), ("body", toJson body), ("nondep", toJson nd)])
    | .lit (.natVal n) => pure ("lit", [("literal", Json.arr #[toJson "natVal", toJson (toString n)])])
    | .lit (.strVal s) => pure ("lit", [("literal", Json.arr #[toJson "strVal", toJson s])])
    | .mdata d b => do
      let body ← continuationValueAuditEmitExpr output seen next b
      pure ("mdata", [("metadata", continuationValueAuditMetadata d), ("body", toJson body)])
    | .proj n i s => do
      let struct ← continuationValueAuditEmitExpr output seen next s
      pure ("proj", [("type_name", continuationValueAuditName n),
        ("index", toJson (toString i)), ("struct", toJson struct)])
  let id ← next.get
  next.set (id + 1)
  seen.modify fun cache ↦ cache.insert e id
  let row := Json.mkObj ([("id", toJson id), ("ctor", toJson tag)] ++ fields)
  output.putStrLn ("CONTINUATION_VALUE_UNIQUENESS_EXPR_NODE " ++ row.compress)
  output.flush
  return id

run_cmd do
  let output ← liftIO (IO.FS.Handle.mk "/dev/stdout" .append)
  let seen ← liftIO (IO.mkRef (mkPtrMap (α := Expr) (β := Nat)))
  let next ← liftIO (IO.mkRef (0 : Nat))
  let weird := Name.str (.num (.str .anonymous "seg.with.dot") 17) "weird@name"
  let uv := Level.max (.param weird) (.imax (.succ .zero) (.mvar ⟨weird⟩))
  let shared := Expr.const weird [.zero, .succ .zero, uv]
  let text := "αx  end"
  let sub : Substring.Raw := ⟨text, ⟨2⟩, ⟨4⟩⟩
  let original := SourceInfo.original sub ⟨2⟩ sub ⟨4⟩
  let synthetic := SourceInfo.synthetic ⟨2⟩ ⟨4⟩ true
  let syntaxValue := Syntax.node original weird #[.missing, .atom synthetic "token",
    .ident .none sub weird [.namespace weird, .decl weird ["f", "g"]]]
  let metadata : MData := ⟨[
    (`duplicate, .ofString "first"), (`duplicate, .ofString "second"),
    (`boolean, .ofBool true), (`name, .ofName weird), (`natural, .ofNat (2^128)),
    (`integer, .ofInt (-17)), (`syntax, .ofSyntax syntaxValue)]⟩
  let terms : Array (String × Expr) := #[
    ("shared", shared),
    ("app-shared", .app shared shared),
    ("bvar", .bvar 2),
    ("fvar", .fvar ⟨weird⟩),
    ("mvar", .mvar ⟨weird⟩),
    ("sort", .sort uv),
    ("lambda-x", .lam `x shared (.bvar 0) .default),
    ("lambda-y", .lam `y shared (.bvar 0) .default),
    ("lambda-implicit", .lam `x shared (.bvar 0) .implicit),
    ("forall-strict", .forallE `x shared (.bvar 0) .strictImplicit),
    ("forall-instance", .forallE `x shared (.bvar 0) .instImplicit),
    ("let-dependent", .letE `x shared shared (.bvar 0) false),
    ("let-nondependent", .letE `x shared shared (.bvar 0) true),
    ("nat-literal", .lit (.natVal (2^128))),
    ("string-literal", .lit (.strVal "α\"\\\n")),
    ("metadata", .mdata metadata shared),
    ("metadata-reordered", .mdata ⟨metadata.entries.reverse⟩ shared),
    ("projection", .proj weird 3 shared)]
  for (label, expr) in terms do
    let root ← liftIO (continuationValueAuditEmitExpr output seen next expr)
    liftIO <| output.putStrLn ("DAG_FIXTURE_ROOT " ++
      (Json.mkObj [("name", toJson label), ("root", toJson root)]).compress)
    liftIO output.flush
  let count ← liftIO next.get
  liftIO <| output.putStrLn ("DAG_FIXTURE_TOTAL " ++
    (Json.mkObj [("nodes", toJson count), ("roots", toJson terms.size)]).compress)
  liftIO output.flush
