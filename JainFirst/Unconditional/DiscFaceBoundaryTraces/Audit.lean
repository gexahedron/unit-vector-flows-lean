module

public import JainFirst.Unconditional.DiscFaceBoundaryTraces.CompactPlaneImage
import all JainFirst.Unconditional.DiscFaceBoundaryTraces.CompactPlaneImage
import Lean

/-!
# Exhaustive origin and recursive-axiom audit of disc-face boundary traces

Enumerate all declarations actually originating in the implementation,
including private/generated declarations. Check every required public head's
origin, visibility and kind. Recursive axioms are restricted to `propext`,
`Classical.choice` and `Quot.sound`.

This initial checkpoint audits the generic geometric engine. It does not
claim acceptance of the retained-family blueprint action.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscFaceBoundaryTraces.CompactPlaneImage, #[
      (`JainFirst.Unconditional.DiscFaceBoundaryTraces.exists_uniform_plane_image_radius, "theorem"),
      (`JainFirst.Unconditional.DiscFaceBoundaryTraces.exists_uniform_fibre_trace_radii, "theorem")])]
  unless scopes.size == 1 do
    throwError "Disc-face boundary traces must audit exactly one implementation origin"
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
    if imp.module.toString.startsWith "JainFirst.Unconditional.DiscFaceBoundaryTraces." then
      unless owners.contains imp.module do
        throwError m!"Imported disc-face boundary-trace source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated disc-face boundary-trace origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc-face boundary-trace implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Local-S equation-passage origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Local-S equation-passage origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty disc-face boundary-trace actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated disc-face boundary-trace required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported disc-face boundary-trace public head: {name}"
      if isPrivateName name then
        throwError m!"Required disc-face boundary-trace head is private: {name}"
      unless names.contains name do
        throwError m!"Required disc-face boundary-trace head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing disc-face boundary-trace declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating disc-face boundary-trace declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc-face boundary-trace axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_FACE_BOUNDARY_TRACES_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"DISC_FACE_BOUNDARY_TRACES_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 2 do
    throwError "Disc-face boundary traces must audit exactly two required public theorems"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_FACE_BOUNDARY_TRACES_SUMMARY {summary.compress}"
