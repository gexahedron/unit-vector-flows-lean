module

public import JainFirst.Unconditional.NativeLimitUniqueness.StripUniqueness
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscOverlap
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscFaces
import all JainFirst.Unconditional.NativeLimitUniqueness.StripUniqueness
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscOverlap
import all JainFirst.Unconditional.NativeLimitUniqueness.DiscFaces
import Lean

/-! Exhaustive actual-origin, public-type, kind and recursive-axiom audit of the saved native-limit uniqueness proof components. This audit grants no acceptance to the unfinished full compactification action. -/

open Lean Elab Command

/-- Remove indentation directives while retaining every representation text fragment. -/
private def nativeLimitAuditEraseIndent : Std.Format → Std.Format
  | .nil => .nil
  | .line => .line
  | .align force => .align force
  | .text s => .text s
  | .nest _ f => nativeLimitAuditEraseIndent f
  | .append f g =>
      .append (nativeLimitAuditEraseIndent f) (nativeLimitAuditEraseIndent g)
  | .group f behavior => .group (nativeLimitAuditEraseIndent f) behavior
  | .tag n f => .tag n (nativeLimitAuditEraseIndent f)

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.NativeLimitUniqueness.StripUniqueness, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.map_eq_shift_of_bounded_centres, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.full_chords_eq_of_map_eq_shift, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.stripPoint_eq_of_bounded_centres, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscOverlap, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.dist_le_of_core_capture, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.node_distance_le_boundaryCentre_distance, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.one_le_boundaryCentre_distance_of_side_ne, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.side_and_node_bound_of_core_overlap, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.side_and_node_bound_of_captured_mass, "theorem")]),
    (`JainFirst.Unconditional.NativeLimitUniqueness.DiscFaces, #[
      (`JainFirst.Unconditional.NativeLimitUniqueness.affineGauge_standardCayley, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.fibre_eq_of_affine_read, "theorem"),
      (`JainFirst.Unconditional.NativeLimitUniqueness.face_eq_of_affine_read, "theorem")])]
  unless scopes.size == 3 do
    throwError "Native limit uniqueness must audit exactly three implementation origins"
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
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.NativeLimitUniqueness." then
      unless owners.contains imp.module do
        throwError m!"Imported native limit uniqueness source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated native limit uniqueness origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native limit uniqueness implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native limit uniqueness origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native limit uniqueness origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty native limit uniqueness actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated native limit uniqueness required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native limit uniqueness public head: {name}"
      if isPrivateName name then
        throwError m!"Required native limit uniqueness head is private: {name}"
      unless names.contains name do
        throwError m!"Required native limit uniqueness head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing native limit uniqueness declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating native limit uniqueness declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native limit uniqueness axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("required_type", if requiredNames.contains name then toJson ((nativeLimitAuditEraseIndent (repr info.type)).pretty) else Json.null),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_LIMIT_UNIQUENESS_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_LIMIT_UNIQUENESS_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 11 do
    throwError "Native limit uniqueness must audit exactly eleven required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_LIMIT_UNIQUENESS_SUMMARY {summary.compress}"
