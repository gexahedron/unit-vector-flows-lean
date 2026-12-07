module

public import JainFirst.Pairwise.NativeOrdinaryCoherentRecovery
import all JainFirst.Pairwise.NativeOrdinaryCoherentRecovery
import Lean

/-!
Exhaustive actual-origin and recursive axiom audit for the original-packet
ordinary recovery adapters. Every originating private/generated declaration
is checked, together with the ownership, export and theorem kind of the five
public heads. This does not certify a coherent-family producer or promote
an unattached application to the selected coherent family.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeOrdinaryCoherentRecovery
  let required : Array Name := #[
    `JainFirst.Pairwise.NativeOrdinaryCoherentRecovery.nativeStrip_eq_of_map_eq,
    `JainFirst.Pairwise.NativeOrdinaryCoherentRecovery.existsUnique_nativeStrip,
    `JainFirst.Pairwise.NativeOrdinaryCoherentRecovery.recoveryProperties_of_originalLocalPacket,
    `JainFirst.Pairwise.NativeOrdinaryCoherentRecovery.exists_invariantNeck_of_originalLocalPacket,
    `JainFirst.Pairwise.NativeOrdinaryCoherentRecovery.exists_suppliedRecovery_invariantNeck_of_originalLocalPacket]
  unless required.size == 5 do
    throwError "Ordinary recovery audit must check five public theorem heads"
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Missing ordinary recovery implementation origin"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Ordinary recovery origin must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Ordinary recovery origin must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Empty ordinary recovery actual-origin inventory"
  for name in required do
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported ordinary recovery public head: {name}"
    if isPrivateName name then
      throwError m!"Required ordinary recovery head is private: {name}"
    unless names.contains name do
      throwError m!"Required ordinary recovery head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError m!"Required ordinary recovery head is not a theorem: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut observedAxioms : Array Name := #[]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive ordinary recovery axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("required_public", toJson (required.contains name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"NATIVE_ORDINARY_COHERENT_RECOVERY_AXIOMS {row.compress}"
  let summary := Json.mkObj [
    ("origins", toJson (1 : Nat)),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_ORDINARY_COHERENT_RECOVERY_SUMMARY {summary.compress}"
