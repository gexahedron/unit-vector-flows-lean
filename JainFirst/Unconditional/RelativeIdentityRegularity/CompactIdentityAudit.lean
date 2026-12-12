module

public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactLocal
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactLocal
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactAmbient
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactAmbient
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactActual
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactActual
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGrowing
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactGrowing
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactStationary
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactStationary
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactPhysical
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactPhysical
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactSpheres
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactSpheres
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactTorus
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactTorus
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
import all JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
import Lean

/-! Identity-face regularity on the selected compact charts -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.RelativeIdentityRegularity.compactRestrictedChart
#check @JainFirst.Unconditional.RelativeIdentityRegularity.compactRestrictedRealTube
#check @JainFirst.Unconditional.RelativeIdentityRegularity.compactRestrictedRealTube_vertical
#check @JainFirst.Unconditional.RelativeIdentityRegularity.local_spatial_realization
#check @JainFirst.Unconditional.RelativeIdentityRegularity.local_spatial_surjective
#check @JainFirst.Unconditional.RelativeIdentityRegularity.compact_spatial_structure
#check @JainFirst.Unconditional.RelativeIdentityRegularity.compact_spatial_hamiltonian
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.identity_core_residual
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.identity_state_surjective
#check @JainFirst.Unconditional.RelativeContinuationFredholm.identity_base_strip
#check @JainFirst.Unconditional.RelativeContinuationFredholm.OriginalCompactLocalZerosAt.identity_state
#check @JainFirst.Unconditional.RelativeIdentityRegularity.forget_weight_injective
#check @JainFirst.Unconditional.RelativeIdentityRegularity.invertible_growing_of_directional_interval
#check @JainFirst.Unconditional.RelativeIdentityRegularity.constant_features_bound
#check @JainFirst.Unconditional.RelativeIdentityRegularity.stationary_at_gap
#check @JainFirst.Unconditional.RelativeIdentityRegularity.stationary_zero_hamiltonian
#check @JainFirst.Unconditional.RelativeIdentityRegularity.stationary_physical
#check @JainFirst.Unconditional.RelativeIdentityRegularity.selected_sphere_regular
#check @JainFirst.Unconditional.RelativeIdentityRegularity.selected_torus_regular
#check @JainFirst.Unconditional.RelativeContinuationFredholm.CompactIdentityRegularAt
#check @JainFirst.Unconditional.RelativeContinuationFredholm.selected_sphere_identity
#check @JainFirst.Unconditional.RelativeContinuationFredholm.selected_torus_identity

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactLocal,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactAmbient,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactActual,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactGrowing,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactStationary,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactPhysical,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactSpheres,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactTorus,
    `JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RelativeIdentityRegularity.compactRestrictedChart,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactLocal, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.compactRestrictedRealTube,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactLocal, "definition"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.compactRestrictedRealTube_vertical,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactLocal, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.local_spatial_realization,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactLocal, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.local_spatial_surjective,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactLocal, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.compact_spatial_structure,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactAmbient, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.compact_spatial_hamiltonian,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactAmbient, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.identity_core_residual,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactActual, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.identity_state_surjective,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactActual, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.identity_base_strip,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.OriginalCompactLocalZerosAt.identity_state,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.forget_weight_injective,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactGrowing, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.invertible_growing_of_directional_interval,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactGrowing, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.constant_features_bound,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactStationary, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.stationary_at_gap,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactStationary, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.stationary_zero_hamiltonian,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactPhysical, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.stationary_physical,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactPhysical, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.selected_sphere_regular,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactSpheres, "theorem"),
    (`JainFirst.Unconditional.RelativeIdentityRegularity.selected_torus_regular,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactTorus, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.CompactIdentityRegularAt,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph, "definition"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.selected_sphere_identity,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.selected_torus_identity,
      `JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph, "theorem")]
  for owner in owners do
    unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
        env.imports.any (fun i ↦ i.module == owner && i.isExported) do
      throwError m!"missing a direct public import or full import of {owner}"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if owners.contains full.header.moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc).qsort Name.quickLt
  let required := contracts.map Prod.fst
  for (head, origin, declKind) in contracts do
    unless names.contains head && exported.contains head && !isPrivateName head do
      throwError m!"missing public contract: {head}"
    let some idx := full.getModuleIdxFor? head
      | throwError m!"missing implementation origin: {head}"
    unless full.header.moduleNames[idx.toNat]! == origin do
      throwError m!"wrong owner of {head}"
    let some info := full.find? head
      | throwError m!"missing contract: {head}"
    match info, declKind with
    | .thmInfo _, "theorem" => pure ()
    | .defnInfo _, "definition" => pure ()
    | .inductInfo _, "inductive" => pure ()
    | _, _ => throwError m!"incorrect declaration kind for {head}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"open theorem type: {head}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some info := full.find? name
      | throwError m!"missing declaration: {name}"
    if let .axiomInfo _ := info then throwError m!"new axiom: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError m!"unexpected axiom in {name}: {ax}"
    let some idx := full.getModuleIdxFor? name
      | throwError m!"missing declaration origin: {name}"
    let owner := full.header.moduleNames[idx.toNat]!
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("required", toJson (required.contains name)), ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"COMPACT_IDENTITY_REGULARITY_AXIOMS {row.compress}"
  logInfo m!"COMPACT_IDENTITY_REGULARITY_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
