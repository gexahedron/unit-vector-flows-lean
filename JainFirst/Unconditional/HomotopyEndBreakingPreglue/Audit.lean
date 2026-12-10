module

public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Generic
public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
import all JainFirst.Unconditional.HomotopyEndBreakingPreglue.Generic
import all JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
import Lean

/-!
# Exhaustive end-breaking preglue audit

Every declaration originating in the two implementation modules is audited,
including private and compiler-generated declarations. Every source-declared
public head, and all fields and constructors of the two tail contracts, is
required with its literal module and declaration kind. Complete exported types
and all definition bodies are emitted. The inherited preglue formulas and
complete certificate constructors are emitted separately, with their original
module checked; they are not counted as new implementation.

Recursive axioms are restricted to `propext`, `Classical.choice`, and
`Quot.sound`. Raw expressions use the already accepted lossless streaming DAG
serializer from ContinuationBreakingValueUniqueness.Audit, renamed locally.
Its unsafe operation is pointer-identity memoization in a diagnostic tool;
none of the mathematical implementation uses unsafe declarations.
-/

open Lean Elab Command

private def homotopyEndPreglueAuditName : Name → Json
  | .anonymous => Json.arr #[toJson "anonymous"]
  | .str p s => Json.arr #[toJson "str", homotopyEndPreglueAuditName p, toJson s]
  | .num p n => Json.arr #[toJson "num", homotopyEndPreglueAuditName p, toJson (toString n)]

private def homotopyEndPreglueAuditLevel : Level → Json
  | .zero => Json.arr #[toJson "zero"]
  | .succ u => Json.arr #[toJson "succ", homotopyEndPreglueAuditLevel u]
  | .max u v => Json.arr #[toJson "max", homotopyEndPreglueAuditLevel u, homotopyEndPreglueAuditLevel v]
  | .imax u v => Json.arr #[toJson "imax", homotopyEndPreglueAuditLevel u, homotopyEndPreglueAuditLevel v]
  | .param n => Json.arr #[toJson "param", homotopyEndPreglueAuditName n]
  | .mvar id => Json.arr #[toJson "mvar", homotopyEndPreglueAuditName id.name]

private def homotopyEndPreglueAuditSubstring (s : Substring.Raw) : Json :=
  Json.arr #[toJson s.str, toJson (toString s.startPos.byteIdx), toJson (toString s.stopPos.byteIdx)]

private def homotopyEndPreglueAuditSourceInfo : SourceInfo → Json
  | .none => Json.arr #[toJson "none"]
  | .synthetic p q c => Json.arr #[toJson "synthetic", toJson (toString p.byteIdx),
      toJson (toString q.byteIdx), toJson c]
  | .original l p t q => Json.arr #[toJson "original", homotopyEndPreglueAuditSubstring l,
      toJson (toString p.byteIdx), homotopyEndPreglueAuditSubstring t, toJson (toString q.byteIdx)]

private def homotopyEndPreglueAuditPreresolved : Syntax.Preresolved → Json
  | .namespace n => Json.arr #[toJson "namespace", homotopyEndPreglueAuditName n]
  | .decl n fs => Json.arr #[toJson "decl", homotopyEndPreglueAuditName n, toJson fs]

private partial def homotopyEndPreglueAuditSyntax : Syntax → Json
  | .missing => Json.arr #[toJson "missing"]
  | .node i k args => Json.arr #[toJson "node", homotopyEndPreglueAuditSourceInfo i,
      homotopyEndPreglueAuditName k, Json.arr (args.map homotopyEndPreglueAuditSyntax)]
  | .atom i v => Json.arr #[toJson "atom", homotopyEndPreglueAuditSourceInfo i, toJson v]
  | .ident i r v ps => Json.arr #[toJson "ident", homotopyEndPreglueAuditSourceInfo i,
      homotopyEndPreglueAuditSubstring r, homotopyEndPreglueAuditName v,
      Json.arr (ps.toArray.map homotopyEndPreglueAuditPreresolved)]

private def homotopyEndPreglueAuditDataValue : DataValue → Json
  | .ofString s => Json.arr #[toJson "ofString", toJson s]
  | .ofBool b => Json.arr #[toJson "ofBool", toJson b]
  | .ofName n => Json.arr #[toJson "ofName", homotopyEndPreglueAuditName n]
  | .ofNat n => Json.arr #[toJson "ofNat", toJson (toString n)]
  | .ofInt i => Json.arr #[toJson "ofInt", toJson (toString i)]
  | .ofSyntax s => Json.arr #[toJson "ofSyntax", homotopyEndPreglueAuditSyntax s]

private def homotopyEndPreglueAuditMetadata (d : MData) : Json :=
  Json.arr (d.entries.toArray.map fun (k, v) ↦
    Json.arr #[homotopyEndPreglueAuditName k, homotopyEndPreglueAuditDataValue v])

private def homotopyEndPreglueAuditBinderInfo : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

/-- Stream postorder nodes. Every child reference is less than its parent id;
the memo holds the actual Expr object, so no pointer address is reused. -/
private unsafe def homotopyEndPreglueAuditEmitExpr
    (output : IO.FS.Handle) (seen : IO.Ref (PtrMap Expr Nat)) (next : IO.Ref Nat)
    (e : Expr) : IO Nat := do
  if let some id := (← seen.get).find? e then
    return id
  let (tag, fields) ← match e with
    | .bvar i => pure ("bvar", [("index", toJson (toString i))])
    | .fvar id => pure ("fvar", [("name", homotopyEndPreglueAuditName id.name)])
    | .mvar id => pure ("mvar", [("name", homotopyEndPreglueAuditName id.name)])
    | .sort u => pure ("sort", [("level", homotopyEndPreglueAuditLevel u)])
    | .const n us => pure ("const", [("name", homotopyEndPreglueAuditName n),
        ("levels", Json.arr (us.toArray.map homotopyEndPreglueAuditLevel))])
    | .app f a => do
      let fn ← homotopyEndPreglueAuditEmitExpr output seen next f
      let arg ← homotopyEndPreglueAuditEmitExpr output seen next a
      pure ("app", [("fn", toJson fn), ("arg", toJson arg)])
    | .lam n t b bi => do
      let ty ← homotopyEndPreglueAuditEmitExpr output seen next t
      let body ← homotopyEndPreglueAuditEmitExpr output seen next b
      pure ("lam", [("name", homotopyEndPreglueAuditName n), ("type", toJson ty),
        ("body", toJson body), ("binder_info", homotopyEndPreglueAuditBinderInfo bi)])
    | .forallE n t b bi => do
      let ty ← homotopyEndPreglueAuditEmitExpr output seen next t
      let body ← homotopyEndPreglueAuditEmitExpr output seen next b
      pure ("forallE", [("name", homotopyEndPreglueAuditName n), ("type", toJson ty),
        ("body", toJson body), ("binder_info", homotopyEndPreglueAuditBinderInfo bi)])
    | .letE n t v b nd => do
      let ty ← homotopyEndPreglueAuditEmitExpr output seen next t
      let value ← homotopyEndPreglueAuditEmitExpr output seen next v
      let body ← homotopyEndPreglueAuditEmitExpr output seen next b
      pure ("letE", [("name", homotopyEndPreglueAuditName n), ("type", toJson ty),
        ("value", toJson value), ("body", toJson body), ("nondep", toJson nd)])
    | .lit (.natVal n) => pure ("lit", [("literal", Json.arr #[toJson "natVal", toJson (toString n)])])
    | .lit (.strVal s) => pure ("lit", [("literal", Json.arr #[toJson "strVal", toJson s])])
    | .mdata d b => do
      let body ← homotopyEndPreglueAuditEmitExpr output seen next b
      pure ("mdata", [("metadata", homotopyEndPreglueAuditMetadata d), ("body", toJson body)])
    | .proj n i s => do
      let struct ← homotopyEndPreglueAuditEmitExpr output seen next s
      pure ("proj", [("type_name", homotopyEndPreglueAuditName n),
        ("index", toJson (toString i)), ("struct", toJson struct)])
  let id ← next.get
  next.set (id + 1)
  seen.modify fun cache ↦ cache.insert e id
  let row := Json.mkObj ([("id", toJson id), ("ctor", toJson tag)] ++ fields)
  output.putStrLn ("HOMOTOPY_END_PREGLUE_EXPR_NODE " ++ row.compress)
  output.flush
  return id

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.Generic, #[
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.NegativeExactTail, "inductive"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.PositiveExactTail, "inductive"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.negativeBreakingPreglueAtLength_of_tail, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.exists_negativeBreakingPreglueAt_of_tail, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.positiveBreakingPreglueAtLength_of_tail, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.exists_positiveBreakingPreglueAt_of_tail, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.NegativeExactTail.mk, "constructor"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.NegativeExactTail.coefficients, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.NegativeExactTail.lower_eq, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.NegativeExactTail.upper_eq, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.PositiveExactTail.mk, "constructor"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.PositiveExactTail.coefficients, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.PositiveExactTail.lower_eq, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.PositiveExactTail.upper_eq, "theorem")]),
    (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main, #[
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.lowerTrack_negative_tail, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.lowerTrack_positive_tail, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.coordinates, "definition"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.negativeExactTail, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.positiveExactTail, "theorem"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.PaperHomotopyEndBreakingPreglues, "definition"),
      (`JainFirst.Unconditional.HomotopyEndBreakingPreglue.paperHomotopyEndBreakingPreglues, "theorem")])]
  unless scopes.size == 2 && scopes.foldl (fun n row ↦ n + row.2.size) 0 == 21 do
    throwError "End-breaking preglue fixed public inventory changed"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let owners := scopes.map Prod.fst
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.HomotopyEndBreakingPreglue." then
      unless owners.contains imp.module do
        throwError m!"Imported end-breaking preglue source omitted from origin inventory: {imp.module}"
  let auditOutput ← liftIO (IO.FS.Handle.mk "/dev/stdout" .append)
  let emit (marker : String) (row : Json) : CommandElabM Unit := do
    liftIO do
      auditOutput.putStrLn (marker ++ " " ++ row.compress)
      auditOutput.flush
  let render (e : Expr) : CommandElabM String := do
    liftTermElabM do
      withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
        return (← Meta.ppExpr e).pretty (width := 1000000)
  let dagSeen ← liftIO (IO.mkRef (mkPtrMap (α := Expr) (β := Nat)))
  let dagNext ← liftIO (IO.mkRef (0 : Nat))
  let raw (e : Expr) : CommandElabM Json := do
    let root ← liftIO (homotopyEndPreglueAuditEmitExpr auditOutput dagSeen dagNext e)
    return Json.mkObj [("format", toJson "lean-expr-dag-v1"), ("root", toJson root)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut checkedAll : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut printedDefinitions : Array Name := #[]
  let mut printedPublic : Array Name := #[]
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated end-breaking preglue origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing end-breaking preglue implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"End-breaking preglue origin requires a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"End-breaking preglue origin requires a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty || required.isEmpty then
      throwError m!"Empty end-breaking preglue origin or required-head inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated end-breaking preglue required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported end-breaking preglue public head: {name}"
      if isPrivateName name then
        throwError m!"Required end-breaking preglue public head is private: {name}"
      unless names.contains name do
        throwError m!"Required end-breaking preglue head has the wrong actual origin: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing end-breaking preglue declaration information: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut originAxioms : Array Name := #[]
    for name in names do
      if checkedAll.contains name then
        throwError m!"End-breaking preglue declaration counted twice: {name}"
      checkedAll := checkedAll.push name
      let some info := fullEnv.find? name
        | throwError m!"Missing actual-origin end-breaking preglue declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open elaborated type in end-breaking preglue implementation: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive end-breaking preglue axiom in {name}: {axiomName}"
        unless originAxioms.contains axiomName do
          originAxioms := originAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      emit "HOMOTOPY_END_PREGLUE_AXIOMS" (Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))])
      if publicEnv.contains name then
        let renderedType ← render info.type
        if renderedType.contains '⋯' then
          throwError m!"Incomplete end-breaking preglue public type rendering: {name}"
        printedPublic := printedPublic.push name
        let rawType ← raw info.type
        emit "HOMOTOPY_END_PREGLUE_PUBLIC" (Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson (kindOf info)),
          ("required_public", toJson (requiredNames.contains name)),
          ("level_parameters", toJson (info.levelParams.map Name.toString)),
          ("type_fingerprint", toJson ((hash info.type).toNat)),
          ("type", toJson renderedType),
          ("type_expr", rawType)])
      match info with
      | .defnInfo declaration =>
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Open end-breaking preglue definition body: {name}"
        let renderedBody ← render declaration.value
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete end-breaking preglue definition rendering: {name}"
        printedDefinitions := printedDefinitions.push name
        let rawBody ← raw declaration.value
        emit "HOMOTOPY_END_PREGLUE_DEFINITION" (Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("private", toJson (isPrivateName name)),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody),
          ("body_expr", rawBody)])
      | _ => pure ()
    emit "HOMOTOPY_END_PREGLUE_ORIGIN" (Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson required.size),
      ("distinct_axioms", toJson ((originAxioms.qsort Name.quickLt).map Name.toString))])
  for name in checkedPublic do
    unless printedPublic.contains name do
      throwError m!"Required end-breaking preglue public type was not printed: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing end-breaking preglue required declaration: {name}"
    if kindOf info == "definition" then
      unless printedDefinitions.contains name do
        throwError m!"Required end-breaking preglue definition body was not printed: {name}"
  let inherited : Array (Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBreakingPreglue.negativeRaw, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingPreglue.negativeBreakingPreglue, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAtLength.mk, "constructor"),
    (`JainFirst.Unconditional.ContinuationBreakingPreglue.NegativeBreakingPreglueAt.mk, "constructor"),
    (`JainFirst.Unconditional.ContinuationBreakingPreglue.positiveRaw, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingPreglue.positiveBreakingPreglue, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAtLength.mk, "constructor"),
    (`JainFirst.Unconditional.ContinuationBreakingPreglue.PositiveBreakingPreglueAt.mk, "constructor"),
    (`JainFirst.Unconditional.ContinuationBreakingPreglue.BreakingPreglues, "definition")]
  unless inherited.size == 9 do
    throwError "End-breaking preglue inherited contract inventory changed"
  let mut inheritedBodies := 0
  for (name, expectedKind) in inherited do
    let inheritedOwner :=
      if name == `JainFirst.Unconditional.ContinuationBreakingPreglue.BreakingPreglues then
        `JainFirst.Unconditional.ContinuationBreakingPreglue.ClassesMoving
      else `JainFirst.Unconditional.ContinuationBreakingPreglue.Main
    unless publicEnv.contains name do
      throwError m!"Missing original preglue contract head: {name}"
    let some moduleIdx := fullEnv.getModuleIdxFor? name
      | throwError m!"Missing original preglue contract origin: {name}"
    unless fullEnv.header.moduleNames[moduleIdx.toNat]! == inheritedOwner do
      throwError m!"Original preglue contract has wrong actual origin: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing original preglue contract: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Original preglue contract has wrong kind: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive original preglue axiom: {name}: {axiomName}"
    let renderedType ← render info.type
    if renderedType.contains '⋯' then
      throwError m!"Incomplete original preglue contract type: {name}"
    let rawType ← raw info.type
    let body ← match info with
      | .defnInfo declaration => do
        let renderedBody ← render declaration.value
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete original preglue definition: {name}"
        let rawBody ← raw declaration.value
        pure (Json.mkObj [("body", toJson renderedBody), ("body_expr", rawBody)])
      | _ => pure Json.null
    if kindOf info == "definition" then inheritedBodies := inheritedBodies + 1
    emit "HOMOTOPY_END_PREGLUE_INHERITED" (Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson inheritedOwner.toString),
      ("kind", toJson (kindOf info)),
      ("type", toJson renderedType),
      ("type_expr", rawType),
      ("definition", body),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))])
  let dagNodeCount ← liftIO dagNext.get
  emit "HOMOTOPY_END_PREGLUE_TOTAL" (Json.mkObj [
    ("raw_expression_format", toJson "lean-expr-dag-v1"),
    ("expr_dag_nodes", toJson dagNodeCount),
    ("expr_dag_roots", toJson (printedPublic.size + printedDefinitions.size + inherited.size + inheritedBodies)),
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson checkedAll.size),
    ("private", toJson ((checkedAll.filter isPrivateName).size)),
    ("exported", toJson printedPublic.size),
    ("required_public", toJson checkedPublic.size),
    ("printed_definition_bodies", toJson printedDefinitions.size),
    ("inherited_contract_heads", toJson inherited.size),
    ("inherited_definition_bodies", toJson inheritedBodies),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))])
