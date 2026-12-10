module

public import JainFirst.Unconditional.CylindricalContinuationEnergy.Core
public import JainFirst.Unconditional.CylindricalContinuationEnergy.Endpoints
public import JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalArea
public import JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaRelative
public import JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaSelected
public import JainFirst.Unconditional.CylindricalContinuationEnergy.Bounds
public import JainFirst.Unconditional.CylindricalContinuationEnergy.Paper
import all JainFirst.Unconditional.CylindricalContinuationEnergy.Core
import all JainFirst.Unconditional.CylindricalContinuationEnergy.Endpoints
import all JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalArea
import all JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaRelative
import all JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaSelected
import all JainFirst.Unconditional.CylindricalContinuationEnergy.Bounds
import all JainFirst.Unconditional.CylindricalContinuationEnergy.Paper
import Lean

/-!
# Exhaustive original-source audit for cylindrical continuation energy

Each implementation module is imported both publicly and with private data.
The compiler's actual origin table, not a namespace-prefix approximation,
selects every declaration, including private and generated declarations.
Every originating declaration is checked recursively against the standard
three axioms; new axioms, unsafe declarations and partial declarations are
rejected. Required public heads have their exact origin and kind checked.

Every exported declaration's full elaborated type and every originating
non-proof definition body are printed, together with a lossless raw expression
DAG. The serializer is reused from the accepted continuation value-uniqueness
audit: exact object identity only interns output nodes and has no mathematical
role. Proof acceptance still requires independent original-contract and
compiler-artifact review.
-/

open Lean Elab Command

private def cylindricalEnergyAuditName : Name → Json
  | .anonymous => Json.arr #[toJson "anonymous"]
  | .str p s => Json.arr #[toJson "str", cylindricalEnergyAuditName p, toJson s]
  | .num p n => Json.arr #[toJson "num", cylindricalEnergyAuditName p, toJson (toString n)]

private def cylindricalEnergyAuditLevel : Level → Json
  | .zero => Json.arr #[toJson "zero"]
  | .succ u => Json.arr #[toJson "succ", cylindricalEnergyAuditLevel u]
  | .max u v => Json.arr #[toJson "max", cylindricalEnergyAuditLevel u, cylindricalEnergyAuditLevel v]
  | .imax u v => Json.arr #[toJson "imax", cylindricalEnergyAuditLevel u, cylindricalEnergyAuditLevel v]
  | .param n => Json.arr #[toJson "param", cylindricalEnergyAuditName n]
  | .mvar id => Json.arr #[toJson "mvar", cylindricalEnergyAuditName id.name]

private def cylindricalEnergyAuditSubstring (s : Substring.Raw) : Json :=
  Json.arr #[toJson s.str, toJson (toString s.startPos.byteIdx), toJson (toString s.stopPos.byteIdx)]

private def cylindricalEnergyAuditSourceInfo : SourceInfo → Json
  | .none => Json.arr #[toJson "none"]
  | .synthetic p q c => Json.arr #[toJson "synthetic", toJson (toString p.byteIdx),
      toJson (toString q.byteIdx), toJson c]
  | .original l p t q => Json.arr #[toJson "original", cylindricalEnergyAuditSubstring l,
      toJson (toString p.byteIdx), cylindricalEnergyAuditSubstring t, toJson (toString q.byteIdx)]

private def cylindricalEnergyAuditPreresolved : Syntax.Preresolved → Json
  | .namespace n => Json.arr #[toJson "namespace", cylindricalEnergyAuditName n]
  | .decl n fs => Json.arr #[toJson "decl", cylindricalEnergyAuditName n, toJson fs]

private partial def cylindricalEnergyAuditSyntax : Syntax → Json
  | .missing => Json.arr #[toJson "missing"]
  | .node i k args => Json.arr #[toJson "node", cylindricalEnergyAuditSourceInfo i,
      cylindricalEnergyAuditName k, Json.arr (args.map cylindricalEnergyAuditSyntax)]
  | .atom i v => Json.arr #[toJson "atom", cylindricalEnergyAuditSourceInfo i, toJson v]
  | .ident i r v ps => Json.arr #[toJson "ident", cylindricalEnergyAuditSourceInfo i,
      cylindricalEnergyAuditSubstring r, cylindricalEnergyAuditName v,
      Json.arr (ps.toArray.map cylindricalEnergyAuditPreresolved)]

private def cylindricalEnergyAuditDataValue : DataValue → Json
  | .ofString s => Json.arr #[toJson "ofString", toJson s]
  | .ofBool b => Json.arr #[toJson "ofBool", toJson b]
  | .ofName n => Json.arr #[toJson "ofName", cylindricalEnergyAuditName n]
  | .ofNat n => Json.arr #[toJson "ofNat", toJson (toString n)]
  | .ofInt i => Json.arr #[toJson "ofInt", toJson (toString i)]
  | .ofSyntax s => Json.arr #[toJson "ofSyntax", cylindricalEnergyAuditSyntax s]

private def cylindricalEnergyAuditMetadata (d : MData) : Json :=
  Json.arr (d.entries.toArray.map fun (k, v) ↦
    Json.arr #[cylindricalEnergyAuditName k, cylindricalEnergyAuditDataValue v])

private def cylindricalEnergyAuditBinderInfo : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

/-- Stream postorder nodes. Every child reference is less than its parent id;
the memo holds the actual Expr object, so no pointer address is reused. -/
private unsafe def cylindricalEnergyAuditEmitExpr
    (output : IO.FS.Handle) (seen : IO.Ref (PtrMap Expr Nat)) (next : IO.Ref Nat)
    (e : Expr) : IO Nat := do
  if let some id := (← seen.get).find? e then
    return id
  let (tag, fields) ← match e with
    | .bvar i => pure ("bvar", [("index", toJson (toString i))])
    | .fvar id => pure ("fvar", [("name", cylindricalEnergyAuditName id.name)])
    | .mvar id => pure ("mvar", [("name", cylindricalEnergyAuditName id.name)])
    | .sort u => pure ("sort", [("level", cylindricalEnergyAuditLevel u)])
    | .const n us => pure ("const", [("name", cylindricalEnergyAuditName n),
        ("levels", Json.arr (us.toArray.map cylindricalEnergyAuditLevel))])
    | .app f a => do
      let fn ← cylindricalEnergyAuditEmitExpr output seen next f
      let arg ← cylindricalEnergyAuditEmitExpr output seen next a
      pure ("app", [("fn", toJson fn), ("arg", toJson arg)])
    | .lam n t b bi => do
      let ty ← cylindricalEnergyAuditEmitExpr output seen next t
      let body ← cylindricalEnergyAuditEmitExpr output seen next b
      pure ("lam", [("name", cylindricalEnergyAuditName n), ("type", toJson ty),
        ("body", toJson body), ("binder_info", cylindricalEnergyAuditBinderInfo bi)])
    | .forallE n t b bi => do
      let ty ← cylindricalEnergyAuditEmitExpr output seen next t
      let body ← cylindricalEnergyAuditEmitExpr output seen next b
      pure ("forallE", [("name", cylindricalEnergyAuditName n), ("type", toJson ty),
        ("body", toJson body), ("binder_info", cylindricalEnergyAuditBinderInfo bi)])
    | .letE n t v b nd => do
      let ty ← cylindricalEnergyAuditEmitExpr output seen next t
      let value ← cylindricalEnergyAuditEmitExpr output seen next v
      let body ← cylindricalEnergyAuditEmitExpr output seen next b
      pure ("letE", [("name", cylindricalEnergyAuditName n), ("type", toJson ty),
        ("value", toJson value), ("body", toJson body), ("nondep", toJson nd)])
    | .lit (.natVal n) => pure ("lit", [("literal", Json.arr #[toJson "natVal", toJson (toString n)])])
    | .lit (.strVal s) => pure ("lit", [("literal", Json.arr #[toJson "strVal", toJson s])])
    | .mdata d b => do
      let body ← cylindricalEnergyAuditEmitExpr output seen next b
      pure ("mdata", [("metadata", cylindricalEnergyAuditMetadata d), ("body", toJson body)])
    | .proj n i s => do
      let struct ← cylindricalEnergyAuditEmitExpr output seen next s
      pure ("proj", [("type_name", cylindricalEnergyAuditName n),
        ("index", toJson (toString i)), ("struct", toJson struct)])
  let id ← next.get
  next.set (id + 1)
  seen.modify fun cache ↦ cache.insert e id
  let row := Json.mkObj ([("id", toJson id), ("ctor", toJson tag)] ++ fields)
  output.putStrLn ("CYLINDRICAL_CONTINUATION_ENERGY_EXPR_NODE " ++ row.compress)
  output.flush
  return id


run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.CylindricalContinuationEnergy.Core, #[
      (`JainFirst.Unconditional.CylindricalContinuationEnergy.exists_energy_bound_of_area_calibration, "theorem"),
      (`JainFirst.Unconditional.CylindricalContinuationEnergy.exists_uniform_energy_bound_of_finite_fibres, "theorem")]),
    (`JainFirst.Unconditional.CylindricalContinuationEnergy.Endpoints, #[
      (`JainFirst.Unconditional.CylindricalContinuationEnergy.retained_moving_start_chords_finite, "theorem"),
      (`JainFirst.Unconditional.CylindricalContinuationEnergy.retained_moving_finish_chords_finite, "theorem")]),
    (`JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalArea, #[
      (`JainFirst.Unconditional.CylindricalContinuationEnergy.physicalAreaLimit_le_of_capped_windows, "theorem"),
      (`JainFirst.Unconditional.CylindricalContinuationEnergy.energy_le_of_capped_windows, "theorem")]),
    (`JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaRelative, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.relativePhysicalArea_cappedWindow, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_energy_le_actualSewnArea_on_ball, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_energy_le_actualCollaredArea_on_ball, "theorem")]),
    (`JainFirst.Unconditional.CylindricalContinuationEnergy.PhysicalAreaSelected, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_energy_le_actualSewnArea_on_ball, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_energy_le_actualCollaredArea_on_ball, "theorem")]),
    (`JainFirst.Unconditional.CylindricalContinuationEnergy.Bounds, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_energy_le_originalDegree_fixed_ends, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_energy_le_originalDegree_fixed_ends, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_uniform_energy_le_originalDegree, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_uniform_energy_le_originalDegree, "theorem")]),
    (`JainFirst.Unconditional.CylindricalContinuationEnergy.Paper, #[
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_common_cylindrical_continuation_energy_bound, "theorem"),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_selected_cylindrical_continuation_energy_bound, "theorem")])]
  unless scopes.size == 7 && scopes.foldl (fun n row ↦ n + row.2.size) 0 == 17 do
    throwError "Cylindrical continuation energy: fixed implementation/head inventory changed"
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
    if imp.module.toString.startsWith "JainFirst.Unconditional.CylindricalContinuationEnergy." then
      unless owners.contains imp.module do
        throwError m!"Imported cylindrical-energy source omitted from origin inventory: {imp.module}"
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
    let root ← liftIO (cylindricalEnergyAuditEmitExpr auditOutput dagSeen dagNext e)
    return Json.mkObj [("format", toJson "lean-expr-dag-v1"), ("root", toJson root)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut checkedAll : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut printedTypes : Array Name := #[]
  let mut printedPublic : Array Name := #[]
  let mut printedDefinitions : Array Name := #[]
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated cylindrical-energy origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical-energy implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical-energy origin requires a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical-energy origin requires a direct import-all: {owner}"
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    if names.isEmpty || required.isEmpty then
      throwError m!"Empty cylindrical-energy origin or required-head inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated cylindrical-energy required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical-energy public head: {name}"
      if isPrivateName name then
        throwError m!"Required cylindrical-energy public head is private: {name}"
      unless names.contains name do
        throwError m!"Required cylindrical-energy head has the wrong actual origin: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing cylindrical-energy declaration information: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut originAxioms : Array Name := #[]
    for name in names do
      if checkedAll.contains name then
        throwError m!"Cylindrical-energy declaration counted twice: {name}"
      checkedAll := checkedAll.push name
      let some info := fullEnv.find? name
        | throwError m!"Missing actual-origin cylindrical-energy declaration: {name}"
      if kindOf info == "axiom" then
        throwError m!"A new axiom originates in cylindrical continuation energy: {name}"
      if info.isUnsafe || info.isPartial then
        throwError m!"Unsafe or partial cylindrical-energy declaration: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Open elaborated type in cylindrical-energy implementation: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical-energy axiom in {name}: {axiomName}"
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
        ("unsafe", toJson info.isUnsafe),
        ("partial", toJson info.isPartial),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      emit "CYLINDRICAL_CONTINUATION_ENERGY_AXIOMS" row
      let renderedType ← render info.type
      if renderedType.contains '⋯' then
        throwError m!"Incomplete cylindrical-energy type rendering: {name}"
      printedTypes := printedTypes.push name
      let rawType ← raw info.type
      let typeRow := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType),
        ("type_expr", rawType)]
      if publicEnv.contains name then
        printedPublic := printedPublic.push name
        emit "CYLINDRICAL_CONTINUATION_ENERGY_PUBLIC" typeRow
      else
        emit "CYLINDRICAL_CONTINUATION_ENERGY_PRIVATE_TYPE" typeRow
      match info with
      | .defnInfo declaration =>
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Open cylindrical-energy definition body: {name}"
        let renderedBody ← render declaration.value
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete cylindrical-energy definition rendering: {name}"
        printedDefinitions := printedDefinitions.push name
        let rawBody ← raw declaration.value
        let bodyRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("private", toJson (isPrivateName name)),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody),
          ("body_expr", rawBody)]
        emit "CYLINDRICAL_CONTINUATION_ENERGY_DEFINITION" bodyRow
      | _ => pure ()
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson required.size),
      ("distinct_axioms", toJson ((originAxioms.qsort Name.quickLt).map Name.toString))]
    emit "CYLINDRICAL_CONTINUATION_ENERGY_ORIGIN" summary
  unless printedTypes.size == checkedAll.size do
    throwError "Not every originating cylindrical-energy declaration received a full type"
  for name in checkedPublic do
    unless printedPublic.contains name do
      throwError m!"Required cylindrical-energy public type was not printed: {name}"
  let dagNodeCount ← liftIO dagNext.get
  let summary := Json.mkObj [
    ("raw_expression_format", toJson "lean-expr-dag-v1"),
    ("expr_dag_nodes", toJson dagNodeCount),
    ("expr_dag_roots", toJson (printedTypes.size + printedDefinitions.size)),
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson checkedAll.size),
    ("private", toJson ((checkedAll.filter isPrivateName).size)),
    ("exported", toJson printedPublic.size),
    ("required_public", toJson checkedPublic.size),
    ("printed_types", toJson printedTypes.size),
    ("printed_definition_bodies", toJson printedDefinitions.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  emit "CYLINDRICAL_CONTINUATION_ENERGY_TOTAL" summary
