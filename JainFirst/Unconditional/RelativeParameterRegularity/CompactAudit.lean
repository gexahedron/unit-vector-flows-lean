module

public import JainFirst.Unconditional.RelativeParameterRegularity.CompactLocal
import all JainFirst.Unconditional.RelativeParameterRegularity.CompactLocal
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual
import all JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactGraph
import all JainFirst.Unconditional.RelativeParameterRegularity.CompactGraph
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected
import all JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected
import Lean

/-! Audit the common parameter for all three selected compact round trips. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.RelativeParameterRegularity.CompactRegularAt
#check @JainFirst.Unconditional.RelativeParameterRegularity.compact_local_regular_parameters
#check @JainFirst.Unconditional.RelativeParameterRegularity.compact_face_regular
#check @JainFirst.Unconditional.RelativeParameterRegularity.CompactFibreRegular
#check @JainFirst.Unconditional.RelativeParameterRegularity.residual_compact_fibre
#check @JainFirst.Unconditional.RelativeParameterRegularity.residual_selected_sphere
#check @JainFirst.Unconditional.RelativeParameterRegularity.residual_selected_torus
#check @JainFirst.Unconditional.RelativeParameterRegularity.exists_compact_triple
#check @JainFirst.Unconditional.RelativeParameterRegularity.exists_regular_compact_parameter

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.RelativeParameterRegularity.CompactLocal,
    `JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual,
    `JainFirst.Unconditional.RelativeParameterRegularity.CompactGraph,
    `JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RelativeParameterRegularity.CompactRegularAt,
      `JainFirst.Unconditional.RelativeParameterRegularity.CompactLocal, "definition"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.compact_local_regular_parameters,
      `JainFirst.Unconditional.RelativeParameterRegularity.CompactLocal, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.compact_face_regular,
      `JainFirst.Unconditional.RelativeParameterRegularity.CompactLocal, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.CompactFibreRegular,
      `JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual, "definition"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.residual_compact_fibre,
      `JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.residual_selected_sphere,
      `JainFirst.Unconditional.RelativeParameterRegularity.CompactGraph, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.residual_selected_torus,
      `JainFirst.Unconditional.RelativeParameterRegularity.CompactGraph, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.exists_compact_triple,
      `JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.exists_regular_compact_parameter,
      `JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected, "theorem")]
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
    logInfo m!"COMPACT_PARAMETER_REGULARITY_AXIOMS {row.compress}"
  logInfo m!"COMPACT_PARAMETER_REGULARITY_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
