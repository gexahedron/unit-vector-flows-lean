module

public import JainFirst.Unconditional.RelativeParameterRegularity.Local
import all JainFirst.Unconditional.RelativeParameterRegularity.Local
public import JainFirst.Unconditional.RelativeParameterRegularity.Global
import all JainFirst.Unconditional.RelativeParameterRegularity.Global
public import JainFirst.Unconditional.RelativeParameterRegularity.Moving
import all JainFirst.Unconditional.RelativeParameterRegularity.Moving
public import JainFirst.Unconditional.RelativeParameterRegularity.Residual
import all JainFirst.Unconditional.RelativeParameterRegularity.Residual
public import JainFirst.Unconditional.RelativeParameterRegularity.Selected
import all JainFirst.Unconditional.RelativeParameterRegularity.Selected
import Lean

/-! Single relative parameter for the selected moving homotopies -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.RegularAt
#check @JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.local_regular_parameters
#check @JainFirst.Unconditional.RelativeHomotopyChartCover.geometric_onto_of_state
#check @JainFirst.Unconditional.RelativeHomotopyChartCover.residual_native_relative
#check @JainFirst.Unconditional.RelativeParameterRegularity.MovingRegularAt
#check @JainFirst.Unconditional.RelativeParameterRegularity.moving_centre_readout
#check @JainFirst.Unconditional.RelativeParameterRegularity.moving_local_regular_parameters
#check @JainFirst.Unconditional.RelativeParameterRegularity.moving_face_regular
#check @JainFirst.Unconditional.RelativeParameterRegularity.MovingFibreRegular
#check @JainFirst.Unconditional.RelativeParameterRegularity.residual_moving_fibre
#check @JainFirst.Unconditional.RelativeParameterRegularity.MovingProblemRegular
#check @JainFirst.Unconditional.RelativeParameterRegularity.exists_regular_moving_parameter

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.RelativeParameterRegularity.Local,
    `JainFirst.Unconditional.RelativeParameterRegularity.Global,
    `JainFirst.Unconditional.RelativeParameterRegularity.Moving,
    `JainFirst.Unconditional.RelativeParameterRegularity.Residual,
    `JainFirst.Unconditional.RelativeParameterRegularity.Selected]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.RegularAt,
      `JainFirst.Unconditional.RelativeParameterRegularity.Local, "definition"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.local_regular_parameters,
      `JainFirst.Unconditional.RelativeParameterRegularity.Local, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.geometric_onto_of_state,
      `JainFirst.Unconditional.RelativeParameterRegularity.Global, "theorem"),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.residual_native_relative,
      `JainFirst.Unconditional.RelativeParameterRegularity.Global, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.MovingRegularAt,
      `JainFirst.Unconditional.RelativeParameterRegularity.Moving, "definition"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.moving_centre_readout,
      `JainFirst.Unconditional.RelativeParameterRegularity.Moving, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.moving_local_regular_parameters,
      `JainFirst.Unconditional.RelativeParameterRegularity.Moving, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.moving_face_regular,
      `JainFirst.Unconditional.RelativeParameterRegularity.Moving, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.MovingFibreRegular,
      `JainFirst.Unconditional.RelativeParameterRegularity.Residual, "definition"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.residual_moving_fibre,
      `JainFirst.Unconditional.RelativeParameterRegularity.Residual, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.MovingProblemRegular,
      `JainFirst.Unconditional.RelativeParameterRegularity.Selected, "definition"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.exists_regular_moving_parameter,
      `JainFirst.Unconditional.RelativeParameterRegularity.Selected, "theorem")]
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
    logInfo m!"MOVING_PARAMETER_REGULARITY_AXIOMS {row.compress}"
  logInfo m!"MOVING_PARAMETER_REGULARITY_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
