module

public import JainFirst.Unconditional.CompactCompositionError.Splice
import all JainFirst.Unconditional.CompactCompositionError.Splice
public import JainFirst.Unconditional.CompactCompositionError.Central
import all JainFirst.Unconditional.CompactCompositionError.Central
public import JainFirst.Unconditional.CompactCompositionError.Traces
import all JainFirst.Unconditional.CompactCompositionError.Traces
public import JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Unconditional.CompactCompositionError.Exterior
public import JainFirst.Unconditional.CompactCompositionError.Direction
import all JainFirst.Unconditional.CompactCompositionError.Direction
public import JainFirst.Unconditional.CompactCompositionError.Selected
import all JainFirst.Unconditional.CompactCompositionError.Selected
public import JainFirst.Unconditional.CompactCompositionError.Tails
import all JainFirst.Unconditional.CompactCompositionError.Tails
public import JainFirst.Unconditional.CompactCompositionError.Decay
import all JainFirst.Unconditional.CompactCompositionError.Decay
public import JainFirst.Unconditional.CompactCompositionError.Physical
import all JainFirst.Unconditional.CompactCompositionError.Physical
public import JainFirst.Unconditional.CompactCompositionError.Frames
import all JainFirst.Unconditional.CompactCompositionError.Frames
public import JainFirst.Unconditional.CompactCompositionError.Endpoint
import all JainFirst.Unconditional.CompactCompositionError.Endpoint
public import JainFirst.Unconditional.CompactCompositionError.Restored
import all JainFirst.Unconditional.CompactCompositionError.Restored
public import JainFirst.Unconditional.CompactCompositionError.RoundTrip
import all JainFirst.Unconditional.CompactCompositionError.RoundTrip
public import JainFirst.Unconditional.CompactCompositionError.Uniform
import all JainFirst.Unconditional.CompactCompositionError.Uniform
public import JainFirst.Unconditional.CompactCompositionError.Rigid
import all JainFirst.Unconditional.CompactCompositionError.Rigid
import Lean

/-! Check every public interface and all private, public and generated declarations of the compact composition residual proof. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactCompositionError.formula
#check @JainFirst.Unconditional.CompactCompositionError.formula_left
#check @JainFirst.Unconditional.CompactCompositionError.formula_right
#check @JainFirst.Unconditional.CompactCompositionError.raw
#check @JainFirst.Unconditional.CompactCompositionError.splice
#check @JainFirst.Unconditional.CompactCompositionError.Good
#check @JainFirst.Unconditional.CompactCompositionError.eventually_good
#check @JainFirst.Unconditional.CompactCompositionError.splice_germ
#check @JainFirst.Unconditional.CompactCompositionError.central_bound
#check @JainFirst.Unconditional.CompactCompositionError.splice_paths
#check @JainFirst.Unconditional.CompactCompositionError.splice_traces
#check @JainFirst.Unconditional.CompactCompositionError.exterior_zero
#check @JainFirst.Unconditional.CompactCompositionError.direction_bound
#check @JainFirst.Unconditional.CompactCompositionError.selected_off_window
#check @JainFirst.Unconditional.CompactCompositionError.selected_middle
#check @JainFirst.Unconditional.CompactCompositionError.unperturbed_decay
#check @JainFirst.Unconditional.CompactCompositionError.selected_ambient_decay
#check @JainFirst.Unconditional.CompactCompositionError.composition_bound_tendsto_zero
#check @JainFirst.Unconditional.CompactCompositionError.selected_memLp
#check @JainFirst.Unconditional.CompactCompositionError.selected_physical_small
#check @JainFirst.Unconditional.CompactCompositionError.changing_datum_bound
#check @JainFirst.Unconditional.CompactCompositionError.window_section_bound
#check @JainFirst.Unconditional.CompactCompositionError.rate_of_transverse
#check @JainFirst.Unconditional.CompactCompositionError.coordinates_exist
#check @JainFirst.Unconditional.CompactCompositionError.coordinates
#check @JainFirst.Unconditional.CompactCompositionError.selected_section_small
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Outer
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Middle
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Left
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Right
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.datum
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.chart
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.preglue
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.admissible
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.outer_chords
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.boundary
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.weighted
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.Small
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.small
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.FramedSmall
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.framed_small
#check @JainFirst.Unconditional.CompactCompositionError.uniform_compact_composition
#check @JainFirst.Unconditional.CompactCompositionError.uniform_compact_framed
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.RigidLeft
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.RigidRight
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.RigidPairs
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.matchedPair
#check @JainFirst.Unconditional.CompactCompositionError.RoundTrip.finite_rigidPairs
#check @JainFirst.Unconditional.CompactCompositionError.three_based_composition

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactCompositionError.Splice,
    `JainFirst.Unconditional.CompactCompositionError.Central,
    `JainFirst.Unconditional.CompactCompositionError.Traces,
    `JainFirst.Unconditional.CompactCompositionError.Exterior,
    `JainFirst.Unconditional.CompactCompositionError.Direction,
    `JainFirst.Unconditional.CompactCompositionError.Selected,
    `JainFirst.Unconditional.CompactCompositionError.Tails,
    `JainFirst.Unconditional.CompactCompositionError.Decay,
    `JainFirst.Unconditional.CompactCompositionError.Physical,
    `JainFirst.Unconditional.CompactCompositionError.Frames,
    `JainFirst.Unconditional.CompactCompositionError.Endpoint,
    `JainFirst.Unconditional.CompactCompositionError.Restored,
    `JainFirst.Unconditional.CompactCompositionError.RoundTrip,
    `JainFirst.Unconditional.CompactCompositionError.Uniform,
    `JainFirst.Unconditional.CompactCompositionError.Rigid]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactCompositionError.formula,
      `JainFirst.Unconditional.CompactCompositionError.Splice, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.formula_left,
      `JainFirst.Unconditional.CompactCompositionError.Splice, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.formula_right,
      `JainFirst.Unconditional.CompactCompositionError.Splice, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.raw,
      `JainFirst.Unconditional.CompactCompositionError.Splice, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.splice,
      `JainFirst.Unconditional.CompactCompositionError.Splice, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.Good,
      `JainFirst.Unconditional.CompactCompositionError.Splice, "inductive"),
    (`JainFirst.Unconditional.CompactCompositionError.eventually_good,
      `JainFirst.Unconditional.CompactCompositionError.Splice, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.splice_germ,
      `JainFirst.Unconditional.CompactCompositionError.Central, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.central_bound,
      `JainFirst.Unconditional.CompactCompositionError.Central, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.splice_paths,
      `JainFirst.Unconditional.CompactCompositionError.Traces, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.splice_traces,
      `JainFirst.Unconditional.CompactCompositionError.Traces, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.exterior_zero,
      `JainFirst.Unconditional.CompactCompositionError.Exterior, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.direction_bound,
      `JainFirst.Unconditional.CompactCompositionError.Direction, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.selected_off_window,
      `JainFirst.Unconditional.CompactCompositionError.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.selected_middle,
      `JainFirst.Unconditional.CompactCompositionError.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.unperturbed_decay,
      `JainFirst.Unconditional.CompactCompositionError.Tails, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.selected_ambient_decay,
      `JainFirst.Unconditional.CompactCompositionError.Decay, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.composition_bound_tendsto_zero,
      `JainFirst.Unconditional.CompactCompositionError.Decay, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.selected_memLp,
      `JainFirst.Unconditional.CompactCompositionError.Physical, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.selected_physical_small,
      `JainFirst.Unconditional.CompactCompositionError.Physical, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.changing_datum_bound,
      `JainFirst.Unconditional.CompactCompositionError.Frames, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.window_section_bound,
      `JainFirst.Unconditional.CompactCompositionError.Frames, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.rate_of_transverse,
      `JainFirst.Unconditional.CompactCompositionError.Endpoint, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.coordinates_exist,
      `JainFirst.Unconditional.CompactCompositionError.Endpoint, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.coordinates,
      `JainFirst.Unconditional.CompactCompositionError.Endpoint, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.selected_section_small,
      `JainFirst.Unconditional.CompactCompositionError.Restored, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "inductive"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Outer,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Middle,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Left,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Right,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.datum,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "inductive"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.chart,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.preglue,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.admissible,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.outer_chords,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.boundary,
      `JainFirst.Unconditional.CompactCompositionError.RoundTrip, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.weighted,
      `JainFirst.Unconditional.CompactCompositionError.Uniform, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.Small,
      `JainFirst.Unconditional.CompactCompositionError.Uniform, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.small,
      `JainFirst.Unconditional.CompactCompositionError.Uniform, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.FramedSmall,
      `JainFirst.Unconditional.CompactCompositionError.Uniform, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.Matched.framed_small,
      `JainFirst.Unconditional.CompactCompositionError.Uniform, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.uniform_compact_composition,
      `JainFirst.Unconditional.CompactCompositionError.Uniform, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.uniform_compact_framed,
      `JainFirst.Unconditional.CompactCompositionError.Uniform, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.RigidLeft,
      `JainFirst.Unconditional.CompactCompositionError.Rigid, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.RigidRight,
      `JainFirst.Unconditional.CompactCompositionError.Rigid, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.RigidPairs,
      `JainFirst.Unconditional.CompactCompositionError.Rigid, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.matchedPair,
      `JainFirst.Unconditional.CompactCompositionError.Rigid, "definition"),
    (`JainFirst.Unconditional.CompactCompositionError.RoundTrip.finite_rigidPairs,
      `JainFirst.Unconditional.CompactCompositionError.Rigid, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionError.three_based_composition,
      `JainFirst.Unconditional.CompactCompositionError.Rigid, "theorem")]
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
    logInfo m!"COMPACT_COMPOSITION_ERROR_AXIOMS {row.compress}"
  logInfo m!"COMPACT_COMPOSITION_ERROR_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
