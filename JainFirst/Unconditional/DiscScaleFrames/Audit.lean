module

public import JainFirst.Unconditional.DiscScaleFrames.TargetTransport
import all JainFirst.Unconditional.DiscScaleFrames.TargetTransport
import Lean

/-! Exhaustive actual-origin and standard-three-axiom audit of every owned
positive-scale disc-frame declaration, including private and generated heads.
The explicit public API inventory is checked for origin, visibility and kind.
This initial checkpoint covers target transport; it does not close the action.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscScaleFrames.TargetTransport, #[
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport, "definition"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_flat_readback, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_base, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_symm, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_trans, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_norm, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_inverse_norm, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.targetTransport_operator_bounds, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_inverseTargetTransport_iff, "theorem"),
      (`JainFirst.Unconditional.DiscScaleFrames.continuous_inverseTargetTransport_of_joint_centre_support, "theorem")])]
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
      throwError m!"Repeated disc scale frame origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing disc scale frame implementation origin: {owner}"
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
      throwError m!"Empty disc scale frame actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated disc scale frame required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported disc scale frame public head: {name}"
      if isPrivateName name then
        throwError m!"Required disc scale frame head is private: {name}"
      unless names.contains name do
        throwError m!"Required disc scale frame head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing disc scale frame declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating disc scale frame declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive disc scale frame axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_SCALE_FRAMES_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"DISC_SCALE_FRAMES_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 10 do
    throwError "Disc nonlinear scale audit must check 10 distinct public declaration heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_SCALE_FRAMES_SUMMARY {summary.compress}"
