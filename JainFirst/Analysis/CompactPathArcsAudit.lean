module

public import JainFirst.Analysis.CompactPathArcs
import all JainFirst.Analysis.CompactPathArcs
import Lean

/-!
# Actual-origin audit for compact path arcs

The only implementation owner is `JainFirst.Analysis.CompactPathArcs`.
Every originating declaration is scanned, without a prefix/public/private or
compiler-generated-name filter. Exactly one public theorem head must have the
independently elaborated original contract below. All originating types and
available bodies must be closed, free of sorry, and safe/nonpartial; recursive
axioms are restricted to the standard three.

This audit's local metaprogram declarations are reported separately and never
count as implementation roots or required theorem heads. No in-house Jain audit
helper is imported. No audit-local metaprogram declaration counts as an implementation theorem.
-/

open Lean Elab Command
open Filter Function Set TopologicalSpace Topology
open scoped unitInterval

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Analysis.CompactPathArcs
  let required : Array Name := #[
    `JainFirst.Analysis.CompactPathArcs.exists_injective_arc_in_range]
  unless required.size == 1 do
    throwError "Compact path arcs audit requires one explicit public theorem head"
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Compact path arcs implementation owner is absent"
  unless env.imports.any (fun imp => imp.module == owner && imp.isExported) do
    throwError "Compact path arcs implementation must be a direct public import"
  unless env.imports.any (fun imp => imp.module == owner && imp.importAll) do
    throwError "Compact path arcs implementation must be a direct import-all"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst." && imp.module != owner then
      throwError m!"Unexpected in-house helper import in compact path arcs audit: {imp.module}"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ =>
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc
    ).qsort Name.quickLt
  if names.isEmpty then
    throwError "Compact path arcs actual-origin inventory is empty"
  let exported := names.filter (fun name => publicEnv.contains name && !isPrivateName name)
  unless exported.size == required.size && exported.all required.contains do
    throwError m!"Compact path arcs exported theorem inventory differs from the one required head: {exported}"
  let kindOf : ConstantInfo → String := fun info => match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let render (e : Expr) : CommandElabM String := liftTermElabM do
    withOptions (fun opts =>
      let opts := opts.setBool `pp.deepTerms true
      let opts := opts.set `pp.maxSteps (1000000 : Nat)
      let opts := opts.setBool `pp.proofs true
      let opts := opts.setBool `pp.universes true
      let opts := opts.setBool `pp.funBinderTypes true
      opts.setBool `pp.letVarTypes true) do
      return (← Meta.ppExpr e).pretty (width := 1000000)
  -- Quote a known parameter explicitly instead of a hygienically scoped
  -- literal `u`; both expected types and actual theorem types use this name.
  let auditUniverseName : Name := `compactPathArcsAuditU
  let auditUniverse : Syntax.Level := quote (Level.param auditUniverseName)
  let primaryContract ← `(term|
    ∀ {Y : Type $auditUniverse} [TopologicalSpace Y] [T2Space Y]
      (hloc : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y ℝ, y ∈ e.source)
      {a b : ℝ} (hab : a < b) (h : Icc a b → Y) (hh : Continuous h)
      (hne : h ⟨a, le_rfl, hab.le⟩ ≠ h ⟨b, hab.le, le_rfl⟩),
      ∃ α : Icc (0 : ℝ) 1 → Y,
        Continuous α ∧ Injective α ∧
          α 0 = h ⟨a, le_rfl, hab.le⟩ ∧
          α 1 = h ⟨b, hab.le, le_rfl⟩ ∧ range α ⊆ range h)
  let contracts : Array Syntax := #[primaryContract.raw]
  for i in [:required.size] do
    let name := required[i]!
    unless names.contains name && fullEnv.contains name && publicEnv.contains name &&
        !isPrivateName name do
      throwError m!"Missing, private, nonexported or wrong-owner compact path arcs head: {name}"
    let some info := fullEnv.find? name
      | throwError m!"Missing compact path arcs declaration: {name}"
    match info with
    | .thmInfo _ => pure ()
    | _ => throwError m!"Compact path arcs required head is not a theorem: {name}"
    unless info.levelParams.length == 1 do
      throwError m!"Unexpected compact path arcs universe parameters: {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars || info.type.hasSorry then
      throwError m!"Open or sorry-containing compact path arcs public type: {name}"
    liftTermElabM <| Term.withLevelNames [auditUniverseName] do
      let expectedType ← Term.elabType contracts[i]!
      Term.synthesizeSyntheticMVarsNoPostponing
      let expectedType ← instantiateMVars expectedType
      if expectedType.hasMVar || expectedType.hasFVar || expectedType.hasLooseBVars ||
          expectedType.hasSorry then
        throwError m!"Expected compact path arcs contract did not elaborate closed: {name}"
      let actualType := info.type.instantiateLevelParams info.levelParams [Level.param auditUniverseName]
      unless (← Meta.isDefEq actualType expectedType) do
        throwError m!"Compact path arcs theorem has the wrong complete original contract: {name}"
    let renderedType ← render info.type
    if renderedType.contains '⋯' then
      throwError m!"Incomplete compact path arcs public type rendering: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint_diagnostic", toJson ((hash info.type).toNat)),
      ("type", toJson renderedType),
      ("exact_contract_defeq", toJson true)]
    logInfo m!"COMPACT_PATH_ARCS_PUBLIC {row.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut observedAxioms : Array Name := #[]
  for name in names do
    let some info := fullEnv.find? name
      | throwError m!"Actual-origin compact path arcs declaration disappeared: {name}"
    if info.isUnsafe || info.isPartial then
      throwError m!"Unsafe or partial originating compact path arcs declaration: {name}"
    match info with
    | .axiomInfo _ => throwError m!"New originating compact path arcs axiom: {name}"
    | _ => pure ()
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars || info.type.hasSorry then
      throwError m!"Open or sorry-containing originating compact path arcs type: {name}"
    if let some value := info.value? (allowOpaque := true) then
      if value.hasMVar || value.hasFVar || value.hasLooseBVars || value.hasSorry then
        throwError m!"Open or sorry-containing originating compact path arcs body: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive compact path arcs axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let renderedType ← render info.type
    if renderedType.contains '⋯' then
      throwError m!"Incomplete originating compact path arcs type rendering: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson (required.contains name)),
      ("auxiliary_not_required", toJson (!required.contains name)),
      ("internal_name_diagnostic", toJson name.isInternalDetail),
      ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint_diagnostic", toJson ((hash info.type).toNat)),
      ("type", toJson renderedType),
      ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPACT_PATH_ARCS_DECL {row.compress}"
  let summary := Json.mkObj [
    ("implementation_owner", toJson owner.toString),
    ("origins", toJson (1 : Nat)),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("exported", toJson exported.size),
    ("required_public", toJson required.size),
    ("required_theorems", toJson (1 : Nat)),
    ("auxiliary_not_required", toJson ((names.filter (fun name => !required.contains name)).size)),
    ("internal_name_diagnostic", toJson ((names.filter Name.isInternalDetail).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString)),
    ("coverage", toJson "all actual-origin declarations; no private/generated-name filter")]
  logInfo m!"COMPACT_PATH_ARCS_SUMMARY {summary.compress}"
  -- Imported constants have module indices. None means a declaration introduced
  -- in the current audit environment. These are never implementation credit.
  let auditLocalNames := (fullEnv.constants.fold (init := #[]) fun acc name _ =>
    if (fullEnv.getModuleIdxFor? name).isNone then acc.push name else acc
    ).qsort Name.quickLt
  for name in auditLocalNames do
    let some info := fullEnv.find? name
      | throwError m!"Audit-local declaration disappeared: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("role", toJson "audit-local meta machinery; excluded from implementation credit")]
    logInfo m!"COMPACT_PATH_ARCS_AUDIT_LOCAL {row.compress}"
  let auditScope := Json.mkObj [
    ("audit_module", toJson "JainFirst.Analysis.CompactPathArcsAudit"),
    ("audit_local_declarations_visible_before_command_finishes", toJson auditLocalNames.size),
    ("implementation_declarations", toJson names.size),
    ("audit_local_mathematical_credit", toJson false),
    ("later_audit_compiler_helpers_covered_as_implementation", toJson false)]
  logInfo m!"COMPACT_PATH_ARCS_AUDIT_SCOPE {auditScope.compress}"
