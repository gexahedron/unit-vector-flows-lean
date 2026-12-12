module

public import JainFirst.Unconditional.MovingTransitionIntegral.Scalar
import all JainFirst.Unconditional.MovingTransitionIntegral.Scalar
public import JainFirst.Unconditional.MovingTransitionIntegral.Window
import all JainFirst.Unconditional.MovingTransitionIntegral.Window
public import JainFirst.Unconditional.MovingTransitionIntegral.Chain
import all JainFirst.Unconditional.MovingTransitionIntegral.Chain
public import JainFirst.Unconditional.MovingTransitionIntegral.Clocks
import all JainFirst.Unconditional.MovingTransitionIntegral.Clocks
public import JainFirst.Unconditional.MovingTransitionIntegral.Limits
import all JainFirst.Unconditional.MovingTransitionIntegral.Limits
public import JainFirst.Unconditional.MovingTransitionIntegral.Split
import all JainFirst.Unconditional.MovingTransitionIntegral.Split
public import JainFirst.Unconditional.MovingTransitionIntegral.Finite
import all JainFirst.Unconditional.MovingTransitionIntegral.Finite
public import JainFirst.Unconditional.MovingTransitionIntegral.Long
import all JainFirst.Unconditional.MovingTransitionIntegral.Long
public import JainFirst.Unconditional.MovingTransitionIntegral.Infinite
import all JainFirst.Unconditional.MovingTransitionIntegral.Infinite
public import JainFirst.Unconditional.MovingTransitionIntegral.Application
import all JainFirst.Unconditional.MovingTransitionIntegral.Application
public import JainFirst.Unconditional.MovingTransitionIntegral.Graph
import all JainFirst.Unconditional.MovingTransitionIntegral.Graph
import Lean

/-! Check the actual two comparison windows, signed intermediate endpoints, and the original graph specialization. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.MovingTransitionIntegral.termAt
#check @JainFirst.Unconditional.MovingTransitionIntegral.termAt_native
#check @JainFirst.Unconditional.MovingTransitionIntegral.scalar_limit
#check @JainFirst.Unconditional.MovingTransitionIntegral.term_limit
#check @JainFirst.Unconditional.MovingTransitionIntegral.endFn
#check @JainFirst.Unconditional.MovingTransitionIntegral.Leg
#check @JainFirst.Unconditional.MovingTransitionIntegral.Flat
#check @JainFirst.Unconditional.MovingTransitionIntegral.Flat.leg
#check @JainFirst.Unconditional.MovingTransitionIntegral.Flat.zero
#check @JainFirst.Unconditional.MovingTransitionIntegral.Leg.correction
#check @JainFirst.Unconditional.MovingTransitionIntegral.matched
#check @JainFirst.Unconditional.MovingTransitionIntegral.side
#check @JainFirst.Unconditional.MovingTransitionIntegral.single
#check @JainFirst.Unconditional.MovingTransitionIntegral.roundClock
#check @JainFirst.Unconditional.MovingTransitionIntegral.smooth_single
#check @JainFirst.Unconditional.MovingTransitionIntegral.single_ends
#check @JainFirst.Unconditional.MovingTransitionIntegral.smooth_round
#check @JainFirst.Unconditional.MovingTransitionIntegral.round_ends
#check @JainFirst.Unconditional.MovingTransitionIntegral.round_derivative
#check @JainFirst.Unconditional.MovingTransitionIntegral.continuous_round_derivative
#check @JainFirst.Unconditional.MovingTransitionIntegral.single_leg
#check @JainFirst.Unconditional.MovingTransitionIntegral.round_leg
#check @JainFirst.Unconditional.MovingTransitionIntegral.finite_limit
#check @JainFirst.Unconditional.MovingTransitionIntegral.one_way_limit
#check @JainFirst.Unconditional.MovingTransitionIntegral.recenter
#check @JainFirst.Unconditional.MovingTransitionIntegral.recenter_continuous
#check @JainFirst.Unconditional.MovingTransitionIntegral.recenter_confined
#check @JainFirst.Unconditional.MovingTransitionIntegral.signed_translate
#check @JainFirst.Unconditional.MovingTransitionIntegral.single_integrable
#check @JainFirst.Unconditional.MovingTransitionIntegral.line_translate
#check @JainFirst.Unconditional.MovingTransitionIntegral.line_split
#check @JainFirst.Unconditional.MovingTransitionIntegral.split_terms
#check @JainFirst.Unconditional.MovingTransitionIntegral.finite_chain
#check @JainFirst.Unconditional.MovingTransitionIntegral.long_limit
#check @JainFirst.Unconditional.MovingTransitionIntegral.two_terms
#check @JainFirst.Unconditional.MovingTransitionIntegral.label
#check @JainFirst.Unconditional.MovingTransitionIntegral.label_rest
#check @JainFirst.Unconditional.MovingTransitionIntegral.infinite_chain
#check @JainFirst.Unconditional.MovingTransitionIntegral.OnExtraction
#check @JainFirst.Unconditional.MovingTransitionIntegral.moving_transition_integral
#check @JainFirst.Unconditional.MovingTransitionIntegral.tracePlane
#check @JainFirst.Unconditional.MovingTransitionIntegral.selected_moving_transition_integral

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.MovingTransitionIntegral.Scalar,
    `JainFirst.Unconditional.MovingTransitionIntegral.Window,
    `JainFirst.Unconditional.MovingTransitionIntegral.Chain,
    `JainFirst.Unconditional.MovingTransitionIntegral.Clocks,
    `JainFirst.Unconditional.MovingTransitionIntegral.Limits,
    `JainFirst.Unconditional.MovingTransitionIntegral.Split,
    `JainFirst.Unconditional.MovingTransitionIntegral.Finite,
    `JainFirst.Unconditional.MovingTransitionIntegral.Long,
    `JainFirst.Unconditional.MovingTransitionIntegral.Infinite,
    `JainFirst.Unconditional.MovingTransitionIntegral.Application,
    `JainFirst.Unconditional.MovingTransitionIntegral.Graph]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.MovingTransitionIntegral.termAt,
      `JainFirst.Unconditional.MovingTransitionIntegral.Scalar, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.termAt_native,
      `JainFirst.Unconditional.MovingTransitionIntegral.Scalar, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.scalar_limit,
      `JainFirst.Unconditional.MovingTransitionIntegral.Scalar, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.term_limit,
      `JainFirst.Unconditional.MovingTransitionIntegral.Window, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.endFn,
      `JainFirst.Unconditional.MovingTransitionIntegral.Chain, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.Leg,
      `JainFirst.Unconditional.MovingTransitionIntegral.Chain, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.Flat,
      `JainFirst.Unconditional.MovingTransitionIntegral.Chain, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.Flat.leg,
      `JainFirst.Unconditional.MovingTransitionIntegral.Chain, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.Flat.zero,
      `JainFirst.Unconditional.MovingTransitionIntegral.Chain, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.Leg.correction,
      `JainFirst.Unconditional.MovingTransitionIntegral.Chain, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.matched,
      `JainFirst.Unconditional.MovingTransitionIntegral.Chain, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.side,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.single,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.roundClock,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.smooth_single,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.single_ends,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.smooth_round,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.round_ends,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.round_derivative,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.continuous_round_derivative,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.single_leg,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.round_leg,
      `JainFirst.Unconditional.MovingTransitionIntegral.Clocks, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.finite_limit,
      `JainFirst.Unconditional.MovingTransitionIntegral.Limits, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.one_way_limit,
      `JainFirst.Unconditional.MovingTransitionIntegral.Limits, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.recenter,
      `JainFirst.Unconditional.MovingTransitionIntegral.Split, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.recenter_continuous,
      `JainFirst.Unconditional.MovingTransitionIntegral.Split, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.recenter_confined,
      `JainFirst.Unconditional.MovingTransitionIntegral.Split, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.signed_translate,
      `JainFirst.Unconditional.MovingTransitionIntegral.Split, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.single_integrable,
      `JainFirst.Unconditional.MovingTransitionIntegral.Split, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.line_translate,
      `JainFirst.Unconditional.MovingTransitionIntegral.Split, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.line_split,
      `JainFirst.Unconditional.MovingTransitionIntegral.Split, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.split_terms,
      `JainFirst.Unconditional.MovingTransitionIntegral.Split, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.finite_chain,
      `JainFirst.Unconditional.MovingTransitionIntegral.Finite, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.long_limit,
      `JainFirst.Unconditional.MovingTransitionIntegral.Long, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.two_terms,
      `JainFirst.Unconditional.MovingTransitionIntegral.Long, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.label,
      `JainFirst.Unconditional.MovingTransitionIntegral.Long, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.label_rest,
      `JainFirst.Unconditional.MovingTransitionIntegral.Long, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.infinite_chain,
      `JainFirst.Unconditional.MovingTransitionIntegral.Infinite, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.OnExtraction,
      `JainFirst.Unconditional.MovingTransitionIntegral.Application, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.moving_transition_integral,
      `JainFirst.Unconditional.MovingTransitionIntegral.Application, "theorem"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.tracePlane,
      `JainFirst.Unconditional.MovingTransitionIntegral.Graph, "definition"),
    (`JainFirst.Unconditional.MovingTransitionIntegral.selected_moving_transition_integral,
      `JainFirst.Unconditional.MovingTransitionIntegral.Graph, "theorem")]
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
    logInfo m!"MOVING_TRANSITION_INTEGRAL_AXIOMS {row.compress}"
  logInfo m!"MOVING_TRANSITION_INTEGRAL_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
