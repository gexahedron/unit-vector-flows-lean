module

public import JainFirst.Unconditional.DiscNonlinear.Scale
import all JainFirst.Unconditional.DiscNonlinear.Scale
import Lean

/-!
Exhaustive actual-origin and recursive-axiom audit of the actual marked-disc
scale construction. Every manually named public head is checked for origin,
export visibility and declaration kind. Every private/generated declaration
from the implementation is also inventoried and checked recursively.

This audit certifies the explicit scale and raw-jet obstruction, not the
still-open full minimal-disc nonlinear-remainder action.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscNonlinear.Scale, #[
      (`JainFirst.Unconditional.DiscNonlinear.radialRadius, "definition"),
      (`JainFirst.Unconditional.DiscNonlinear.scaleFactor, "definition"),
      (`JainFirst.Unconditional.DiscNonlinear.conformalDensity, "definition"),
      (`JainFirst.Unconditional.DiscNonlinear.radialRadius_pos, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.radialRadius_sq, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.le_radialRadius, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.contDiff_radialRadius, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.scaleFactor_pos, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.scaleFactor_le_one, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.contDiff_scaleFactor, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.conformalDensity_pos, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.contDiff_conformalDensity, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.scaleFactor_eq_one, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.conformalDensity_eq_one, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.scaleFactor_core, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.scaleFactor_core_le_radius, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.scaleFactor_zero, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.scaleFactor_mul_fderiv_core_le, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.exists_scaleFactor_mul_fderiv_le, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.conformal_fourthPower_eq, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.conformal_fourthPower_le, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.norm_fderiv_discCoordinate_at_node, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.exists_node_derivative_gt, "theorem"),
      (`JainFirst.Unconditional.DiscNonlinear.not_uniform_fderiv_discCoordinate, "theorem")])]
  unless scopes.size == 1 do
    throwError "Disc nonlinear scale audit must check one implementation origin"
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
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated disc nonlinear scale origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc nonlinear scale implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Disc nonlinear scale origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Disc nonlinear scale origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty disc nonlinear scale actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated disc nonlinear scale required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported disc nonlinear scale public head: {name}"
      if isPrivateName name then
        throwError m!"Required disc nonlinear scale head is private: {name}"
      unless names.contains name do
        throwError m!"Required disc nonlinear scale head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing disc nonlinear scale declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating disc nonlinear scale declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc nonlinear scale axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_NONLINEAR_SCALE_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"DISC_NONLINEAR_SCALE_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 24 do
    throwError "Disc nonlinear scale audit must check 24 distinct public declaration heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_NONLINEAR_SCALE_SUMMARY {summary.compress}"
