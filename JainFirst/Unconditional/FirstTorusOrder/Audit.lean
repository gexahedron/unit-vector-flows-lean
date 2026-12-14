module

public import JainFirst.Unconditional.FirstTorusOrder.Coordinate
import all JainFirst.Unconditional.FirstTorusOrder.Coordinate
public import JainFirst.Unconditional.FirstTorusOrder.Degree
import all JainFirst.Unconditional.FirstTorusOrder.Degree
public import JainFirst.Unconditional.FirstTorusOrder.Common
import all JainFirst.Unconditional.FirstTorusOrder.Common
public import JainFirst.Unconditional.FirstTorusOrder.Linear
import all JainFirst.Unconditional.FirstTorusOrder.Linear
public import JainFirst.Unconditional.FirstTorusOrder.Split
import all JainFirst.Unconditional.FirstTorusOrder.Split
public import JainFirst.Unconditional.FirstTorusOrder.Gauge
import all JainFirst.Unconditional.FirstTorusOrder.Gauge
public import JainFirst.Unconditional.FirstTorusOrder.Transport
import all JainFirst.Unconditional.FirstTorusOrder.Transport
public import JainFirst.Unconditional.FirstTorusOrder.Receiver
import all JainFirst.Unconditional.FirstTorusOrder.Receiver
public import JainFirst.Unconditional.FirstTorusOrder.Paper
import all JainFirst.Unconditional.FirstTorusOrder.Paper
public import JainFirst.Unconditional.FirstTorusOrder.Order
import all JainFirst.Unconditional.FirstTorusOrder.Order
public import JainFirst.Unconditional.FirstTorusOrder.Choose
import all JainFirst.Unconditional.FirstTorusOrder.Choose
public import JainFirst.Unconditional.FirstTorusOrder.Selected
import all JainFirst.Unconditional.FirstTorusOrder.Selected
import Lean

/-! Audit invariance under the two incidence transpositions on the common end. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.FirstTorusOrder.permute
#check @JainFirst.Unconditional.FirstTorusOrder.projection
#check @JainFirst.Unconditional.FirstTorusOrder.preserves
#check @JainFirst.Unconditional.FirstTorusOrder.permutePair
#check @JainFirst.Unconditional.FirstTorusOrder.absolute
#check @JainFirst.Unconditional.FirstTorusOrder.relative
#check @JainFirst.Unconditional.FirstTorusOrder.natural
#check @JainFirst.Unconditional.FirstTorusOrder.lift_permute
#check @JainFirst.Unconditional.FirstTorusOrder.degree_permute
#check @JainFirst.Unconditional.FirstTorusOrder.projection_comp
#check @JainFirst.Unconditional.FirstTorusOrder.dart_degree
#check @JainFirst.Unconditional.FirstTorusOrder.same_degrees
#check @JainFirst.Unconditional.FirstTorusOrder.same_label
#check @JainFirst.Unconditional.FirstTorusOrder.same_brane
#check @JainFirst.Unconditional.FirstTorusOrder.same_end_branes
#check @JainFirst.Unconditional.FirstTorusOrder.same_character
#check @JainFirst.Unconditional.FirstTorusOrder.Scalar
#check @JainFirst.Unconditional.FirstTorusOrder.scalar_equiv
#check @JainFirst.Unconditional.FirstTorusOrder.transfer_scalar
#check @JainFirst.Unconditional.FirstTorusOrder.unique_scalar
#check @JainFirst.Unconditional.FirstTorusOrder.full_chords
#check @JainFirst.Unconditional.FirstTorusOrder.diagonal
#check @JainFirst.Unconditional.FirstTorusOrder.vertexSum
#check @JainFirst.Unconditional.FirstTorusOrder.split_square
#check @JainFirst.Unconditional.FirstTorusOrder.scalar_scale
#check @JainFirst.Unconditional.FirstTorusOrder.normalized_square
#check @JainFirst.Unconditional.FirstTorusOrder.ScalarCount
#check @JainFirst.Unconditional.FirstTorusOrder.scalar_count_unique
#check @JainFirst.Unconditional.FirstTorusOrder.to_middle
#check @JainFirst.Unconditional.FirstTorusOrder.Received
#check @JainFirst.Unconditional.FirstTorusOrder.same_scalar
#check @JainFirst.Unconditional.FirstTorusOrder.receives
#check @JainFirst.Unconditional.FirstTorusOrder.transposition
#check @JainFirst.Unconditional.FirstTorusOrder.orders
#check @JainFirst.Unconditional.FirstTorusOrder.Invariant
#check @JainFirst.Unconditional.FirstTorusOrder.change_one
#check @JainFirst.Unconditional.FirstTorusOrder.incidence_order
#check @JainFirst.Unconditional.FirstTorusOrder.Eligible
#check @JainFirst.Unconditional.FirstTorusOrder.Trips
#check @JainFirst.Unconditional.FirstTorusOrder.Selects
#check @JainFirst.Unconditional.FirstTorusOrder.select_trips
#check @JainFirst.Unconditional.FirstTorusOrder.Simultaneous
#check @JainFirst.Unconditional.FirstTorusOrder.simultaneous
#check @JainFirst.Unconditional.FirstTorusOrder.Prepared
#check @JainFirst.Unconditional.FirstTorusOrder.receive_at
#check @JainFirst.Unconditional.FirstTorusOrder.selected_incidence_order

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.FirstTorusOrder.Coordinate,
    `JainFirst.Unconditional.FirstTorusOrder.Degree,
    `JainFirst.Unconditional.FirstTorusOrder.Common,
    `JainFirst.Unconditional.FirstTorusOrder.Linear,
    `JainFirst.Unconditional.FirstTorusOrder.Split,
    `JainFirst.Unconditional.FirstTorusOrder.Gauge,
    `JainFirst.Unconditional.FirstTorusOrder.Transport,
    `JainFirst.Unconditional.FirstTorusOrder.Receiver,
    `JainFirst.Unconditional.FirstTorusOrder.Paper,
    `JainFirst.Unconditional.FirstTorusOrder.Order,
    `JainFirst.Unconditional.FirstTorusOrder.Choose,
    `JainFirst.Unconditional.FirstTorusOrder.Selected]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.FirstTorusOrder.permute,
      `JainFirst.Unconditional.FirstTorusOrder.Coordinate, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.projection,
      `JainFirst.Unconditional.FirstTorusOrder.Coordinate, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.preserves,
      `JainFirst.Unconditional.FirstTorusOrder.Coordinate, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.permutePair,
      `JainFirst.Unconditional.FirstTorusOrder.Coordinate, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.absolute,
      `JainFirst.Unconditional.FirstTorusOrder.Coordinate, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.relative,
      `JainFirst.Unconditional.FirstTorusOrder.Coordinate, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.natural,
      `JainFirst.Unconditional.FirstTorusOrder.Coordinate, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.lift_permute,
      `JainFirst.Unconditional.FirstTorusOrder.Coordinate, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.degree_permute,
      `JainFirst.Unconditional.FirstTorusOrder.Coordinate, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.projection_comp,
      `JainFirst.Unconditional.FirstTorusOrder.Degree, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.dart_degree,
      `JainFirst.Unconditional.FirstTorusOrder.Degree, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.same_degrees,
      `JainFirst.Unconditional.FirstTorusOrder.Degree, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.same_label,
      `JainFirst.Unconditional.FirstTorusOrder.Common, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.same_brane,
      `JainFirst.Unconditional.FirstTorusOrder.Common, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.same_end_branes,
      `JainFirst.Unconditional.FirstTorusOrder.Common, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.same_character,
      `JainFirst.Unconditional.FirstTorusOrder.Common, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.Scalar,
      `JainFirst.Unconditional.FirstTorusOrder.Linear, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.scalar_equiv,
      `JainFirst.Unconditional.FirstTorusOrder.Linear, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.transfer_scalar,
      `JainFirst.Unconditional.FirstTorusOrder.Linear, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.unique_scalar,
      `JainFirst.Unconditional.FirstTorusOrder.Linear, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.full_chords,
      `JainFirst.Unconditional.FirstTorusOrder.Split, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.diagonal,
      `JainFirst.Unconditional.FirstTorusOrder.Split, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.vertexSum,
      `JainFirst.Unconditional.FirstTorusOrder.Split, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.split_square,
      `JainFirst.Unconditional.FirstTorusOrder.Split, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.scalar_scale,
      `JainFirst.Unconditional.FirstTorusOrder.Gauge, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.normalized_square,
      `JainFirst.Unconditional.FirstTorusOrder.Gauge, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.ScalarCount,
      `JainFirst.Unconditional.FirstTorusOrder.Transport, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.scalar_count_unique,
      `JainFirst.Unconditional.FirstTorusOrder.Transport, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.to_middle,
      `JainFirst.Unconditional.FirstTorusOrder.Transport, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.Received,
      `JainFirst.Unconditional.FirstTorusOrder.Receiver, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.same_scalar,
      `JainFirst.Unconditional.FirstTorusOrder.Receiver, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.receives,
      `JainFirst.Unconditional.FirstTorusOrder.Paper, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.transposition,
      `JainFirst.Unconditional.FirstTorusOrder.Order, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.orders,
      `JainFirst.Unconditional.FirstTorusOrder.Order, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.Invariant,
      `JainFirst.Unconditional.FirstTorusOrder.Order, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.change_one,
      `JainFirst.Unconditional.FirstTorusOrder.Order, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.incidence_order,
      `JainFirst.Unconditional.FirstTorusOrder.Order, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.Eligible,
      `JainFirst.Unconditional.FirstTorusOrder.Choose, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.Trips,
      `JainFirst.Unconditional.FirstTorusOrder.Choose, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.Selects,
      `JainFirst.Unconditional.FirstTorusOrder.Choose, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.select_trips,
      `JainFirst.Unconditional.FirstTorusOrder.Choose, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.Simultaneous,
      `JainFirst.Unconditional.FirstTorusOrder.Selected, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.simultaneous,
      `JainFirst.Unconditional.FirstTorusOrder.Selected, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.Prepared,
      `JainFirst.Unconditional.FirstTorusOrder.Selected, "definition"),
    (`JainFirst.Unconditional.FirstTorusOrder.receive_at,
      `JainFirst.Unconditional.FirstTorusOrder.Selected, "theorem"),
    (`JainFirst.Unconditional.FirstTorusOrder.selected_incidence_order,
      `JainFirst.Unconditional.FirstTorusOrder.Selected, "theorem")]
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
    logInfo m!"FIRST_TORUS_ORDER_AXIOMS {row.compress}"
  logInfo m!"FIRST_TORUS_ORDER_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
