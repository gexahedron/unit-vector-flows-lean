module

public import JainFirst.Topology.CompactEscape
import all JainFirst.Topology.CompactEscape
import Lean

/-!
Exhaustive audit of compact escape from the exclusion of subsequential limits.
The implementation origin, not a namespace prefix, determines the inventory.
All private and generated declarations are recursively audited. The three
required public theorem heads retain their actual origin and kernel kind;
their complete elaborated types are emitted for original-contract review.

This audit certifies axiom hygiene and records elaborated contracts. Acceptance
of the blueprint action also requires independent mathematical review and fresh
compiler evidence for these exact sources.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Topology.CompactEscape
  let required : Array Name := #[
    `JainFirst.Topology.CompactEscape.eventually_not_mem_of_no_subseq_limits,
    `JainFirst.Topology.CompactEscape.eventually_not_mem_of_no_subseq_limits_nnreal,
    `JainFirst.Topology.CompactEscape.eventually_outside_compacts_of_no_subseq_limits]
  unless required.size == 3 do
    throwError "Compact escape required public-head inventory changed"
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Missing compact escape implementation origin"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Compact escape implementation must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Compact escape implementation must be a direct import-all"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenRequired : Array Name := #[]
  for name in required do
    if seenRequired.contains name then
      throwError m!"Duplicate compact escape required head: {name}"
    seenRequired := seenRequired.push name
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported compact escape public theorem: {name}"
    if isPrivateName name then
      throwError m!"Compact escape required theorem is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Compact escape theorem has no actual origin: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Compact escape theorem has the wrong actual origin: {name}"
    match fullEnv.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError m!"Compact escape required head is not a theorem: {name}"
  let names := (fullEnv.constants.fold (init := #[]) fun names name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => names
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then names.push name else names
    : Array Name).qsort Name.quickLt
  if names.isEmpty then
    throwError "Compact escape actual-origin inventory is empty"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut observedAxioms : Array Name := #[]
  let mut actualRequired : Array Name := #[]
  for name in names do
    let info := (fullEnv.find? name).get!
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"Compact escape declaration has an open elaborated type: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive compact escape axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf info)),
      ("private", toJson (isPrivateName name)),
      ("exported", toJson (publicEnv.contains name)),
      ("required_public", toJson (required.contains name)),
      ("type_fingerprint", toJson ((hash info.type).toNat)),
      ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COMPACT_ESCAPE_AXIOMS {row.compress}"
    if publicEnv.contains name then
      let renderedType ← liftTermElabM do
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete compact escape public type rendering: {name}"
      let publicRow := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"COMPACT_ESCAPE_PUBLIC {publicRow.compress}"
    if required.contains name then
      actualRequired := actualRequired.push name
  unless actualRequired.size == required.size &&
      required.all (fun name ↦ actualRequired.contains name) do
    throwError "Compact escape actual-origin inventory omits a required theorem"
  let summary := Json.mkObj [
    ("module", toJson owner.toString),
    ("modules", toJson (1 : Nat)),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("exported", toJson ((names.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson required.size),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COMPACT_ESCAPE_TOTAL {summary.compress}"
