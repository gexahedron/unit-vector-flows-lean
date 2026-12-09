module

public import JainFirst.NativePairedCompletedZeroEnergyReadout
import all JainFirst.NativePairedCompletedZeroEnergyReadout
public import JainFirst.Floer.V4.PairExistence.SphereProductStripLongitudinalL2
import all JainFirst.Floer.V4.PairExistence.SphereProductStripLongitudinalL2
public import JainFirst.Pairwise.NativeSelectedStageZeroEnergy
import all JainFirst.Pairwise.NativeSelectedStageZeroEnergy
import Lean

/-! Exhaustive actual-origin and exported-API audit for full-region
selected-stage completed-zero energy integrability. Private and generated
declarations are included. Required theorem heads are checked for their
exact owner, visibility and kernel declaration kind. Recursive axioms are
restricted to the standard three. Source and artifact hashes are bound
externally. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let expected : Array (Name × Array (Name × String)) := #[
    (`JainFirst.NativePairedCompletedZeroEnergyReadout, #[
      (`JainFirst.NativePairedCompletedZero.reference_subtracted_fderiv_apply, "theorem"),
      (`JainFirst.NativePairedCompletedZero.exists_readout_differential_bounds, "theorem"),
      (`JainFirst.NativePairedCompletedZero.exists_reference_subtracted_velocity_bound, "theorem"),
      (`JainFirst.NativePairedCompletedZero.memLp_reference_subtracted_velocity_two, "theorem"),
      (`JainFirst.NativePairedCompletedZero.completed_value_and_velocity_memLp_two, "theorem")]),
    (`JainFirst.Floer.V4.PairExistence.SphereProductStripLongitudinalL2, #[
      (`JainFirst.Floer.V4.sphereProduct_strip_longitudinal_memLp_two, "theorem")]),
    (`JainFirst.Pairwise.NativeSelectedStageZeroEnergy, #[
      (`JainFirst.Pairwise.SelectedStageZero.completedPhysicalSection_zero_finiteEnergy, "theorem"),
      (`JainFirst.Pairwise.SelectedStageZero.selectedSection_zero_finiteEnergy, "theorem")])]
  unless expected.size == 3 do
    throwError "Zero energy audit must check exactly three implementation owners"
  unless expected.foldl (fun (count : Nat) entry ↦ count + entry.2.size) 0 == 8 do
    throwError "Zero energy audit must check exactly eight required public theorem heads"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  for entry in expected do
    let owner := entry.1
    let required := entry.2
    if seenOwners.contains owner then
      throwError m!"Duplicate zero energy implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    if required.isEmpty then
      throwError m!"Zero energy owner has no required exported API: {owner}"
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing zero energy implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Zero energy owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Zero energy owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Zero energy actual-origin inventory is empty: {owner}"
    for requirement in required do
      let name := requirement.1
      let expectedKind := requirement.2
      unless expectedKind == "theorem" do
        throwError m!"Unsupported required zero energy declaration kind: {expectedKind}"
      if seenRequired.contains name then
        throwError m!"Duplicate zero energy public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported zero energy public head: {name}"
      if isPrivateName name then
        throwError m!"Required zero energy head is private: {name}"
      unless names.contains name do
        throwError m!"Required zero energy head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | none => throwError m!"Required zero energy head has no kernel declaration: {name}"
      | some info =>
        unless kindOf info == expectedKind do
          throwError m!"Wrong zero energy declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive zero energy axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let requiredKind := (required.find? (fun requirement ↦ requirement.1 == name)).map Prod.snd
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf (fullEnv.find? name).get!)),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson requiredKind.isSome),
        ("required_kind", toJson requiredKind),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ZERO_ENERGY_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson required.size),
      ("required_theorems", toJson ((required.filter (fun requirement ↦ requirement.2 == "theorem")).size)),
      ("required_definitions", toJson ((required.filter (fun requirement ↦ requirement.2 == "definition")).size)),
      ("required_inductives", toJson ((required.filter (fun requirement ↦ requirement.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"ZERO_ENERGY_ORIGIN {summary.compress}"
