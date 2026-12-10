module

public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core
public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family
public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes
public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper
import all JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core
import all JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family
import all JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes
import all JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper
import Lean

/-!
# Independent complete implementation audit

All four actual implementation origins are inspected, including private and
compiler-generated declarations. The source-declared public inventory is
required with its exact origin and kind. Every exported declaration has its
complete type printed; every originating definition has its complete body
printed. The supplied-correction constructor and all fifteen projections are
required, so the complete hypothesis contract is visible. Recursive axioms
are restricted to propext, Classical.choice and Quot.sound.
Complete JSON rows use one operating-system stdout handle in append mode,
bypassing Lean's isolated-stream buffer. Every full row is flushed immediately.
Raw expressions are lossless shared node tables, with a root for every required
type and body. Exact pointer identity preserves binder names and metadata;
all child references precede their parent. Human-readable output is unchanged.

This audit does not construct the upstream coherent family or its inverse.
-/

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
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core, #[
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.inverse_apply_derivative_of_mem_range, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.inverse_centre_eq_of_known_zero, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_inverse_centre_le_of_known_zero, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_inverse_centre_le_of_quadratic, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_le_two_inverse_centre_of_value_remainder, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.eq_of_zeros_mem_range_of_quadratic, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_spatial_remainder_le_value, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_spatial_offset_remainder_le_value, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.framed_section_remainder_le_value, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.exists_fixed_value_absorption, "theorem")]),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family, #[
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections, "inductive"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.mk, "constructor"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter.mono, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.exists_value_uniqueness, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.FamilyValueUniqueness, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.familyValueUniqueness, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.exists_common_constants, "theorem")]),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes, #[
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compactCorrectionThreshold, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactValueUniqueAfter, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compact_exists_value_uniqueness, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compact_value_unique_mono, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactFiniteValueUniqueness, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compactFiniteValueUniqueness, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.movingCorrectionThreshold, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingValueUniqueAfter, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.moving_exists_value_uniqueness, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.moving_value_unique_mono, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingFiniteValueUniqueness, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.movingFiniteValueUniqueness, "theorem")]),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper, #[
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.PaperValueUniqueness, "definition"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.paperValueUniqueness_of_nonnegative, "theorem"),
      (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.paperValueUniqueness, "theorem")])]
  let structureFields : Array (Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.threshold, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.start_le, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverseBound, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverseBound_pos, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.phase, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverse, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.derivative_comp_inverse, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.norm_inverse_le, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverse_range, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction_range, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction_zero, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.normBound, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.normBound_tendsto, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction_norm_le, "theorem")]
  let structureFieldNames := structureFields.map Prod.fst
  let dataFields := (structureFields.filter (fun field ↦ field.2 == "definition")).map Prod.fst
  let proofFields := (structureFields.filter (fun field ↦ field.2 == "theorem")).map Prod.fst
  let contractDefinitions : Array Name := #[
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.FamilyValueUniqueness,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compactCorrectionThreshold,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactValueUniqueAfter,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactFiniteValueUniqueness,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.movingCorrectionThreshold,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingValueUniqueAfter,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingFiniteValueUniqueness,
    `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.PaperValueUniqueness]
  unless scopes.size == 4 && structureFields.size == 15 && dataFields.size == 6 &&
      proofFields.size == 9 && contractDefinitions.size == 11 do
    throwError "Continuation value uniqueness: fixed inventory shape changed"
  let requiredCount := scopes.foldl (fun n row ↦ n + row.2.size) 0
  unless requiredCount == 35 do
    throwError "Continuation value uniqueness: require exactly 35 public heads"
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
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationBreakingValueUniqueness." then
      unless owners.contains imp.module do
        throwError m!"Imported value-uniqueness source omitted from origin inventory: {imp.module}"
  for (name, expectedKind) in structureFields do
    unless publicEnv.contains name do
      throwError m!"Missing exported supplied-correction field: {name}"
    unless (namesByOrigin.getD
        `JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family #[]).contains name do
      throwError m!"Supplied-correction field has the wrong actual origin: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing supplied-correction field declaration information: {name}"
    unless kindOf info == expectedKind do
      throwError m!"Wrong supplied-correction field kind for {name}: expected {expectedKind}, got {kindOf info}"
  for name in contractDefinitions do
    unless scopes.any (fun row ↦ row.2.any (fun head ↦
        head.1 == name && head.2 == "definition")) do
      throwError m!"Contract definition missing from required public inventory: {name}"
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
    let root ← liftIO (continuationValueAuditEmitExpr auditOutput dagSeen dagNext e)
    return Json.mkObj [("format", toJson "lean-expr-dag-v1"), ("root", toJson root)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut checkedAll : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut printedDefinitions : Array Name := #[]
  let mut printedProjectionProofs : Array Name := #[]
  let mut printedPublic : Array Name := #[]
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated value-uniqueness origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing value-uniqueness implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Value-uniqueness origin requires a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Value-uniqueness origin requires a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty || required.isEmpty then
      throwError m!"Empty value-uniqueness origin or required-head inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated value-uniqueness required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported value-uniqueness public head: {name}"
      if isPrivateName name then
        throwError m!"Required value-uniqueness public head is private: {name}"
      unless names.contains name do
        throwError m!"Required value-uniqueness head has the wrong actual origin: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing value-uniqueness declaration information: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut originAxioms : Array Name := #[]
    for name in names do
      if checkedAll.contains name then
        throwError m!"Value-uniqueness declaration counted twice: {name}"
      checkedAll := checkedAll.push name
      let some info := fullEnv.find? name
        | throwError m!"Missing actual-origin value-uniqueness declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open elaborated type in value-uniqueness implementation: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive value-uniqueness axiom in {name}: {axiomName}"
        unless originAxioms.contains axiomName do
          originAxioms := originAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      emit "CONTINUATION_VALUE_UNIQUENESS_AXIOMS" row
      if publicEnv.contains name then
        let renderedType ← render info.type
        if renderedType.contains '⋯' then
          throwError m!"Incomplete value-uniqueness public type rendering: {name}"
        printedPublic := printedPublic.push name
        let rawType ← raw info.type
        let typeRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("kind", toJson (kindOf info)),
          ("required_public", toJson (requiredNames.contains name)),
          ("structure_field", toJson (structureFieldNames.contains name)),
          ("level_parameters", toJson (info.levelParams.map Name.toString)),
          ("type_fingerprint", toJson ((hash info.type).toNat)),
          ("type", toJson renderedType),
          ("type_expr", rawType)]
        emit "CONTINUATION_VALUE_UNIQUENESS_PUBLIC" typeRow
      match info with
      | .defnInfo declaration =>
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Open value-uniqueness definition body: {name}"
        let renderedBody ← render declaration.value
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete value-uniqueness definition rendering: {name}"
        printedDefinitions := printedDefinitions.push name
        let rawBody ← raw declaration.value
        let bodyRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("contract", toJson (contractDefinitions.contains name)),
          ("structure_field", toJson (structureFieldNames.contains name)),
          ("private", toJson (isPrivateName name)),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody),
          ("body_expr", rawBody)]
        emit "CONTINUATION_VALUE_UNIQUENESS_DEFINITION" bodyRow
      | .thmInfo declaration =>
        if proofFields.contains name then
          if declaration.value.hasMVar || declaration.value.hasFVar ||
              declaration.value.hasLooseBVars then
            throwError m!"Open supplied-correction projection proof: {name}"
          let renderedBody ← render declaration.value
          if renderedBody.contains '⋯' then
            throwError m!"Incomplete supplied-correction projection proof rendering: {name}"
          printedProjectionProofs := printedProjectionProofs.push name
          let rawBody ← raw declaration.value
          let bodyRow := Json.mkObj [
            ("name", toJson name.toString),
            ("module", toJson owner.toString),
            ("structure_field", toJson true),
            ("body_fingerprint", toJson ((hash declaration.value).toNat)),
            ("body", toJson renderedBody),
            ("body_expr", rawBody)]
          emit "CONTINUATION_VALUE_UNIQUENESS_PROJECTION_PROOF" bodyRow
      | _ => pure ()
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson required.size),
      ("distinct_axioms", toJson ((originAxioms.qsort Name.quickLt).map Name.toString))]
    emit "CONTINUATION_VALUE_UNIQUENESS_ORIGIN" summary
  for name in checkedPublic do
    unless printedPublic.contains name do
      throwError m!"Required value-uniqueness public type was not printed: {name}"
  for name in structureFieldNames do
    unless printedPublic.contains name do
      throwError m!"Required supplied-correction field type was not printed: {name}"
  for name in dataFields ++ contractDefinitions do
    unless printedDefinitions.contains name do
      throwError m!"Required value-uniqueness semantic body was not printed: {name}"
  for name in proofFields do
    unless printedProjectionProofs.contains name do
      throwError m!"Required supplied-correction projection proof was not printed: {name}"
  let dagNodeCount ← liftIO dagNext.get
  let summary := Json.mkObj [
    ("raw_expression_format", toJson "lean-expr-dag-v1"),
    ("expr_dag_nodes", toJson dagNodeCount),
    ("expr_dag_roots", toJson (printedPublic.size + printedDefinitions.size + printedProjectionProofs.size)),
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson checkedAll.size),
    ("private", toJson ((checkedAll.filter isPrivateName).size)),
    ("exported", toJson printedPublic.size),
    ("required_public", toJson checkedPublic.size),
    ("printed_definition_bodies", toJson printedDefinitions.size),
    ("printed_projection_proofs", toJson printedProjectionProofs.size),
    ("required_contract_definitions", toJson contractDefinitions.size),
    ("required_structure_fields", toJson structureFields.size),
    ("required_data_fields", toJson dataFields.size),
    ("required_proof_fields", toJson proofFields.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  emit "CONTINUATION_VALUE_UNIQUENESS_TOTAL" summary
