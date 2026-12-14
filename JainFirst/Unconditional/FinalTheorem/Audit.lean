module

public import JainFirst.Unconditional.FinalTheorem.Main
import all JainFirst.Unconditional.FinalTheorem.Main
import all JainFirst.GraphRelabel
import all JainFirst.CubicReduction
import all JainFirst.SphereIntersection
import all JainFirst.Unconditional.SelectedGraphIntersection.Bounds
import all JainFirst.Unconditional.SelectedGraphIntersection.Height
import all JainFirst.Unconditional.SelectedGraphIntersection.Picked
import all JainFirst.Unconditional.SelectedGraphIntersection.Edge
import all JainFirst.Unconditional.SelectedGraphIntersection.Joint
import all JainFirst.Unconditional.SelectedGraphIntersection.Prepare
import all JainFirst.Unconditional.SelectedGraphIntersection.Obstruction
import all JainFirst.Unconditional.SelectedGraphIntersection.Select
import all JainFirst.Unconditional.SelectedGraphIntersection.Paper
import all JainFirst.Unconditional.MovingTotalHomotopy.Paper
import all JainFirst.Unconditional.MovingChainMaps.Paper
import all JainFirst.Unconditional.CompactChainMaps.Paper
import all JainFirst.Unconditional.CompactBasedHomotopies.Paper
import all JainFirst.Unconditional.CobordismTransfer.Paper
import all JainFirst.Unconditional.SelectedTorusError.Paper
import all JainFirst.Unconditional.SelectedEdgeReplacement.Basis
import all JainFirst.Unconditional.SelectedEdgeReplacement.Row
import all JainFirst.Unconditional.SelectedEdgeReplacement.Incoming
import all JainFirst.Unconditional.SelectedEdgeReplacement.Outgoing
import all JainFirst.Unconditional.SelectedEdgeReplacement.Read
import all JainFirst.Unconditional.SelectedEdgeReplacement.Index
import all JainFirst.Unconditional.SelectedEdgeReplacement.Transfer
import all JainFirst.Unconditional.SelectedEdgeReplacement.Labels
import all JainFirst.Unconditional.SelectedEdgeReplacement.Drops
import all JainFirst.Unconditional.SelectedEdgeReplacement.Apply
import all JainFirst.Unconditional.SelectedEdgeReplacement.Paper
import all JainFirst.Unconditional.FirstTorusOrder.Coordinate
import all JainFirst.Unconditional.FirstTorusOrder.Degree
import all JainFirst.Unconditional.FirstTorusOrder.Common
import all JainFirst.Unconditional.FirstTorusOrder.Linear
import all JainFirst.Unconditional.FirstTorusOrder.Split
import all JainFirst.Unconditional.FirstTorusOrder.Gauge
import all JainFirst.Unconditional.FirstTorusOrder.Transport
import all JainFirst.Unconditional.FirstTorusOrder.Receiver
import all JainFirst.Unconditional.FirstTorusOrder.Paper
import all JainFirst.Unconditional.FirstTorusOrder.Order
import all JainFirst.Unconditional.FirstTorusOrder.Choose
import all JainFirst.Unconditional.FirstTorusOrder.Selected
import all JainFirst.Unconditional.SelectedVertexQuadratic.Numerator
import all JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal
import all JainFirst.Unconditional.SelectedVertexZero.Matrix
import all JainFirst.Unconditional.SelectedBaseZero.Split
import all JainFirst.Unconditional.SelectedBaseWitness.Kernel
import all JainFirst.Unconditional.SelectedTerminalWitness.Moving
import all JainFirst.Unconditional.SelectedTerminalWitness.Step
import all JainFirst.Unconditional.SelectedTerminalWitness.Paper
import all JainFirst.Unconditional.CobordismTransfer.Blocks
import all JainFirst.Unconditional.CobordismTransfer.Retract
import all JainFirst.Unconditional.CobordismTransfer.Cylinder
import all JainFirst.Unconditional.CobordismTransfer.Cross
import all JainFirst.Unconditional.RetainedPairSquare.Paper
import all JainFirst.Unconditional.RetainedPairSquare.Native
import all JainFirst.Unconditional.RetainedPairSquare.Packet
import all JainFirst.Validation.OriginalTrinePairSquareEnds
import all JainFirst.Pairwise.PairSquareSupport
import Lean

/-! Verify Jain's first conjecture, the expanded flow statement and the selected proof dependencies. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.jainFirstConjecture
/-- info: 'JainFirst.jainFirstConjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.jainFirstConjecture

/- Check the statement independently of the project's names for the graph,
   the cut predicate, three-space, divergence, a unit flow and the conjecture. -/
universe u v
open scoped BigOperators
open Classical in
example {V : Type u} {E : Type v} [Fintype V] [Fintype E] (tail head : E → V)
    (h : ∀ (cut : V → Bool) (e : E), cut (tail e) ≠ cut (head e) →
      ∃ f : E, f ≠ e ∧ cut (tail f) ≠ cut (head f)) :
    ∃ x : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖x e‖ = 1) ∧
      ∀ w : V, (∑ e, if tail e = w then x e else 0) =
        ∑ e, if head e = w then x e else 0 := by
  obtain ⟨x,hu,hx⟩ := JainFirst.jainFirstConjecture (JainFirst.Graph.mk tail head) h
  exact ⟨x,hu,fun w ↦ sub_eq_zero.mp (hx w)⟩

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.FinalTheorem.Main]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.jainFirstConjecture,
      `JainFirst.Unconditional.FinalTheorem.Main, "theorem")]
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
    logInfo m!"JAIN_FIRST_CONJECTURE_AXIOMS {row.compress}"
  logInfo m!"JAIN_FIRST_CONJECTURE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"

/- Follow the actual proof from Jain's theorem through the final applications.
   Only constants occurring in declaration values are followed. An import or
   a mention in a type by itself cannot establish a path. -/
open Lean Elab Command

set_option maxHeartbeats 3200000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners : Array Name := #[
    `JainFirst.GraphRelabel,
    `JainFirst.CubicReduction,
    `JainFirst.SphereIntersection,
    `JainFirst.Unconditional.SelectedGraphIntersection.Bounds,
    `JainFirst.Unconditional.SelectedGraphIntersection.Height,
    `JainFirst.Unconditional.SelectedGraphIntersection.Picked,
    `JainFirst.Unconditional.SelectedGraphIntersection.Edge,
    `JainFirst.Unconditional.SelectedGraphIntersection.Joint,
    `JainFirst.Unconditional.SelectedGraphIntersection.Prepare,
    `JainFirst.Unconditional.SelectedGraphIntersection.Obstruction,
    `JainFirst.Unconditional.SelectedGraphIntersection.Select,
    `JainFirst.Unconditional.SelectedGraphIntersection.Paper,
    `JainFirst.Unconditional.MovingTotalHomotopy.Paper,
    `JainFirst.Unconditional.MovingChainMaps.Paper,
    `JainFirst.Unconditional.CompactChainMaps.Paper,
    `JainFirst.Unconditional.CompactBasedHomotopies.Paper,
    `JainFirst.Unconditional.CobordismTransfer.Paper,
    `JainFirst.Unconditional.SelectedTorusError.Paper,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Basis,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Row,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Incoming,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Outgoing,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Read,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Index,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Transfer,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Labels,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Drops,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Apply,
    `JainFirst.Unconditional.SelectedEdgeReplacement.Paper,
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
    `JainFirst.Unconditional.FirstTorusOrder.Selected,
    `JainFirst.Unconditional.SelectedVertexQuadratic.Numerator,
    `JainFirst.Unconditional.SelectedVertexDiagonal.Diagonal,
    `JainFirst.Unconditional.SelectedVertexZero.Matrix,
    `JainFirst.Unconditional.SelectedBaseZero.Split,
    `JainFirst.Unconditional.SelectedBaseWitness.Kernel,
    `JainFirst.Unconditional.SelectedTerminalWitness.Moving,
    `JainFirst.Unconditional.SelectedTerminalWitness.Step,
    `JainFirst.Unconditional.SelectedTerminalWitness.Paper,
    `JainFirst.Unconditional.CobordismTransfer.Blocks,
    `JainFirst.Unconditional.CobordismTransfer.Retract,
    `JainFirst.Unconditional.CobordismTransfer.Cylinder,
    `JainFirst.Unconditional.CobordismTransfer.Cross,
    `JainFirst.Unconditional.RetainedPairSquare.Paper,
    `JainFirst.Unconditional.RetainedPairSquare.Native,
    `JainFirst.Unconditional.RetainedPairSquare.Packet,
    `JainFirst.Validation.OriginalTrinePairSquareEnds,
    `JainFirst.Pairwise.PairSquareSupport,
    `JainFirst.Unconditional.FinalTheorem.Main]
  let needed : Array Name := #[
    `JainFirst.jainFirst_of_small,
    `JainFirst.Graph.exists_unitFlow_of_cubic,
    `JainFirst.Graph.sphereIntersection_iff,
    `JainFirst.Unconditional.SelectedGraphIntersection.graph_intersection,
    `JainFirst.Unconditional.SelectedGraphIntersection.with_selection,
    `JainFirst.Unconditional.SelectedGraphIntersection.with_polynomial,
    `JainFirst.Unconditional.SelectedGraphIntersection.hits,
    `JainFirst.Unconditional.SelectedGraphIntersection.joint_cap,
    `JainFirst.Unconditional.SelectedGraphIntersection.invariance,
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_total_homotopy,
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_chain_maps,
    `JainFirst.Unconditional.CompactChainMaps.compact_chain_maps,
    `JainFirst.Unconditional.CompactBasedHomotopies.compact_based_homotopies,
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.cobordism_transfer,
    `JainFirst.Unconditional.SelectedTorusError.torus_cycle_free,
    `JainFirst.Unconditional.SelectedEdgeReplacement.edge_replacement,
    `JainFirst.Unconditional.FirstTorusOrder.selected_incidence_order,
    `JainFirst.Unconditional.SelectedVertexQuadratic.numerator,
    `JainFirst.Unconditional.SelectedVertexDiagonal.diagonal_zero,
    `JainFirst.Unconditional.SelectedVertexZero.matrix_zero,
    `JainFirst.Unconditional.SelectedBaseZero.base_zero,
    `JainFirst.Unconditional.SelectedBaseWitness.one_outside,
    `JainFirst.Unconditional.SelectedBaseWitness.base_failure,
    `JainFirst.Unconditional.SelectedTerminalWitness.drop_at,
    `JainFirst.Unconditional.SelectedTerminalWitness.terminal_witness,
    `JainFirst.Pairwise.NativeCylindricalSelectedComparison.cylinder_retract,
    `JainFirst.Unconditional.RetainedPairSquare.select_six_terms,
    `JainFirst.Unconditional.RetainedPairSquare.below,
    `JainFirst.Unconditional.RetainedPairSquare.six_terms,
    `JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_ends,
    `JainFirst.Pairwise.NativeTorusWeights.pairSquare_six_terms,
    `JainFirst.Pairwise.NativeTorusWeights.pairSquare_degree_support]
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`JainFirst.jainFirstConjecture]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError m!"Missing declaration {n}"
    let some v := c.value? (allowOpaque := true) | continue
    for dep in v.getUsedConstants do
      if seen.contains dep then continue
      let some idx := env.getModuleIdxFor? dep | continue
      if owners.contains env.header.moduleNames[idx.toNat]! then
        todo := todo.push dep
  for n in needed do
    if seen.contains n then
      logInfo m!"JAIN_REACHED {n}"
    else
      throwError m!"Unreached proof input {n}"
