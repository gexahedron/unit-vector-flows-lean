module

public import JainFirst.Unconditional.SelectedGraphIntersection.Bounds
import all JainFirst.Unconditional.SelectedGraphIntersection.Bounds
public import JainFirst.Unconditional.SelectedGraphIntersection.Height
import all JainFirst.Unconditional.SelectedGraphIntersection.Height
public import JainFirst.Unconditional.SelectedGraphIntersection.Picked
import all JainFirst.Unconditional.SelectedGraphIntersection.Picked
public import JainFirst.Unconditional.SelectedGraphIntersection.Edge
import all JainFirst.Unconditional.SelectedGraphIntersection.Edge
public import JainFirst.Unconditional.SelectedGraphIntersection.Joint
import all JainFirst.Unconditional.SelectedGraphIntersection.Joint
public import JainFirst.Unconditional.SelectedGraphIntersection.Prepare
import all JainFirst.Unconditional.SelectedGraphIntersection.Prepare
public import JainFirst.Unconditional.SelectedGraphIntersection.Obstruction
import all JainFirst.Unconditional.SelectedGraphIntersection.Obstruction
public import JainFirst.Unconditional.SelectedGraphIntersection.Select
import all JainFirst.Unconditional.SelectedGraphIntersection.Select
public import JainFirst.Unconditional.SelectedGraphIntersection.Paper
import all JainFirst.Unconditional.SelectedGraphIntersection.Paper
import Lean

/-! Check Theorem 6.4 with its original graph hypotheses and audit all selected family constructions. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.SelectedGraphIntersection.Small
#check @JainFirst.Unconditional.SelectedGraphIntersection.small_open
#check @JainFirst.Unconditional.SelectedGraphIntersection.small_bound
#check @JainFirst.Unconditional.SelectedGraphIntersection.Tiny
#check @JainFirst.Unconditional.SelectedGraphIntersection.tiny_near_zero
#check @JainFirst.Unconditional.SelectedGraphIntersection.ordinary_bound
#check @JainFirst.Unconditional.SelectedGraphIntersection.EndHeight
#check @JainFirst.Unconditional.SelectedGraphIntersection.one_height
#check @JainFirst.Unconditional.SelectedGraphIntersection.heights
#check @JainFirst.Unconditional.SelectedGraphIntersection.Picked
#check @JainFirst.Unconditional.SelectedGraphIntersection.order_cap
#check @JainFirst.Unconditional.SelectedGraphIntersection.ChosenEdge
#check @JainFirst.Unconditional.SelectedGraphIntersection.finite_cap
#check @JainFirst.Unconditional.SelectedGraphIntersection.edge_cap
#check @JainFirst.Unconditional.SelectedGraphIntersection.Ordinary
#check @JainFirst.Unconditional.SelectedGraphIntersection.ordinary_cap
#check @JainFirst.Unconditional.SelectedGraphIntersection.joint_cap
#check @JainFirst.Unconditional.SelectedGraphIntersection.prepare
#check @JainFirst.Unconditional.SelectedGraphIntersection.invariance
#check @JainFirst.Unconditional.SelectedGraphIntersection.hits
#check @JainFirst.Unconditional.SelectedGraphIntersection.with_polynomial
#check @JainFirst.Unconditional.SelectedGraphIntersection.SelectsLocal
#check @JainFirst.Unconditional.SelectedGraphIntersection.with_selection
#check @JainFirst.Unconditional.SelectedGraphIntersection.graph_intersection

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.SelectedGraphIntersection.Bounds,
    `JainFirst.Unconditional.SelectedGraphIntersection.Height,
    `JainFirst.Unconditional.SelectedGraphIntersection.Picked,
    `JainFirst.Unconditional.SelectedGraphIntersection.Edge,
    `JainFirst.Unconditional.SelectedGraphIntersection.Joint,
    `JainFirst.Unconditional.SelectedGraphIntersection.Prepare,
    `JainFirst.Unconditional.SelectedGraphIntersection.Obstruction,
    `JainFirst.Unconditional.SelectedGraphIntersection.Select,
    `JainFirst.Unconditional.SelectedGraphIntersection.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.SelectedGraphIntersection.Small,
      `JainFirst.Unconditional.SelectedGraphIntersection.Bounds, "definition"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.small_open,
      `JainFirst.Unconditional.SelectedGraphIntersection.Bounds, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.small_bound,
      `JainFirst.Unconditional.SelectedGraphIntersection.Bounds, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.Tiny,
      `JainFirst.Unconditional.SelectedGraphIntersection.Bounds, "definition"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.tiny_near_zero,
      `JainFirst.Unconditional.SelectedGraphIntersection.Bounds, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.ordinary_bound,
      `JainFirst.Unconditional.SelectedGraphIntersection.Bounds, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.EndHeight,
      `JainFirst.Unconditional.SelectedGraphIntersection.Height, "definition"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.one_height,
      `JainFirst.Unconditional.SelectedGraphIntersection.Height, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.heights,
      `JainFirst.Unconditional.SelectedGraphIntersection.Height, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.Picked,
      `JainFirst.Unconditional.SelectedGraphIntersection.Picked, "definition"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.order_cap,
      `JainFirst.Unconditional.SelectedGraphIntersection.Picked, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.ChosenEdge,
      `JainFirst.Unconditional.SelectedGraphIntersection.Edge, "definition"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.finite_cap,
      `JainFirst.Unconditional.SelectedGraphIntersection.Edge, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.edge_cap,
      `JainFirst.Unconditional.SelectedGraphIntersection.Edge, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.Ordinary,
      `JainFirst.Unconditional.SelectedGraphIntersection.Joint, "definition"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.ordinary_cap,
      `JainFirst.Unconditional.SelectedGraphIntersection.Joint, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.joint_cap,
      `JainFirst.Unconditional.SelectedGraphIntersection.Joint, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.prepare,
      `JainFirst.Unconditional.SelectedGraphIntersection.Prepare, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.invariance,
      `JainFirst.Unconditional.SelectedGraphIntersection.Prepare, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.hits,
      `JainFirst.Unconditional.SelectedGraphIntersection.Obstruction, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.with_polynomial,
      `JainFirst.Unconditional.SelectedGraphIntersection.Obstruction, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.SelectsLocal,
      `JainFirst.Unconditional.SelectedGraphIntersection.Select, "definition"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.with_selection,
      `JainFirst.Unconditional.SelectedGraphIntersection.Select, "theorem"),
    (`JainFirst.Unconditional.SelectedGraphIntersection.graph_intersection,
      `JainFirst.Unconditional.SelectedGraphIntersection.Paper, "theorem")]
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
    logInfo m!"SELECTED_GRAPH_INTERSECTION_AXIOMS {row.compress}"
  logInfo m!"SELECTED_GRAPH_INTERSECTION_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
