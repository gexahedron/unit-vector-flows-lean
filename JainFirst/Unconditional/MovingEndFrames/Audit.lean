module

public import JainFirst.Unconditional.MovingEndFrames.Joint
import all JainFirst.Unconditional.MovingEndFrames.Joint
public import JainFirst.Unconditional.MovingEndFrames.Restored
import all JainFirst.Unconditional.MovingEndFrames.Restored
public import JainFirst.Unconditional.MovingEndFrames.Domain
import all JainFirst.Unconditional.MovingEndFrames.Domain
public import JainFirst.Unconditional.MovingEndFrames.Features
import all JainFirst.Unconditional.MovingEndFrames.Features
public import JainFirst.Unconditional.MovingEndFrames.Chart
import all JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndFrames.Realize
import all JainFirst.Unconditional.MovingEndFrames.Realize
public import JainFirst.Unconditional.MovingEndFrames.Attach
import all JainFirst.Unconditional.MovingEndFrames.Attach
public import JainFirst.Unconditional.MovingEndFrames.Uniform
import all JainFirst.Unconditional.MovingEndFrames.Uniform
public import JainFirst.Unconditional.MovingEndFrames.Shifts
import all JainFirst.Unconditional.MovingEndFrames.Shifts
public import JainFirst.Unconditional.MovingEndFrames.MapBounds
import all JainFirst.Unconditional.MovingEndFrames.MapBounds
public import JainFirst.Unconditional.MovingEndFrames.Pullback
import all JainFirst.Unconditional.MovingEndFrames.Pullback
public import JainFirst.Unconditional.MovingEndFrames.Rotations
import all JainFirst.Unconditional.MovingEndFrames.Rotations
public import JainFirst.Unconditional.MovingEndFrames.Assembly
import all JainFirst.Unconditional.MovingEndFrames.Assembly
public import JainFirst.Unconditional.MovingEndFrames.Family
import all JainFirst.Unconditional.MovingEndFrames.Family
public import JainFirst.Unconditional.MovingEndFrames.Members
import all JainFirst.Unconditional.MovingEndFrames.Members
public import JainFirst.Unconditional.MovingEndFrames.Traces
import all JainFirst.Unconditional.MovingEndFrames.Traces
public import JainFirst.Unconditional.MovingEndFrames.Original
import all JainFirst.Unconditional.MovingEndFrames.Original
public import JainFirst.Unconditional.MovingEndFrames.Negative
import all JainFirst.Unconditional.MovingEndFrames.Negative
public import JainFirst.Unconditional.MovingEndFrames.Positive
import all JainFirst.Unconditional.MovingEndFrames.Positive
public import JainFirst.Unconditional.MovingEndFrames.Readout
import all JainFirst.Unconditional.MovingEndFrames.Readout
public import JainFirst.Unconditional.MovingEndFrames.Increment
import all JainFirst.Unconditional.MovingEndFrames.Increment
public import JainFirst.Unconditional.MovingEndFrames.Selected
import all JainFirst.Unconditional.MovingEndFrames.Selected
import Lean

/-! Audit of the original restored equations at both ends of a moving homotopy. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.NativeInterface.V2.SpatialStripTube.exists_restored_gauge_family
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.moving_restored_at_positive_neck
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endClock
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endClock_smooth
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endReadout
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endReadout_smooth
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_domain
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endFeatures
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_features
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndBounds
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_chart
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.attach_end_equation
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.uniform_end_equations
#check @JainFirst.Unconditional.ContinuationBreakingFrames.end_chartPreglue
#check @JainFirst.Unconditional.ContinuationBreakingFrames.negative_held_cut
#check @JainFirst.Unconditional.ContinuationBreakingFrames.positive_held_cut
#check @JainFirst.Unconditional.ContinuationBreakingFrames.shifted_strip_derivative
#check @JainFirst.Unconditional.ContinuationBreakingFrames.end_map_bounds
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.reference_sphere_coords
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_pullback
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTransports
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RotationAt
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_rotations
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endFrame
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.assemble_end
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndFamilyAt
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_family
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.autonomous_end_bound
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.moving_end_bound
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.reference_end_traces
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_lower_tangent
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_upper_tangent
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.original_family
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.negative_end_frames
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.positive_end_frames
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endPhysical
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endPhysical_smooth
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endPhysical_uniform
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.features_range
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.physical
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endWidth
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endWidth_pos
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endWidth_interval
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_phase_tails
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.full_ends
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.full_sides
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.anchored
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.fixed_tail
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.selected_end_frames
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.selected_end_traces

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.MovingEndFrames.Joint,
    `JainFirst.Unconditional.MovingEndFrames.Restored,
    `JainFirst.Unconditional.MovingEndFrames.Domain,
    `JainFirst.Unconditional.MovingEndFrames.Features,
    `JainFirst.Unconditional.MovingEndFrames.Chart,
    `JainFirst.Unconditional.MovingEndFrames.Realize,
    `JainFirst.Unconditional.MovingEndFrames.Attach,
    `JainFirst.Unconditional.MovingEndFrames.Uniform,
    `JainFirst.Unconditional.MovingEndFrames.Shifts,
    `JainFirst.Unconditional.MovingEndFrames.MapBounds,
    `JainFirst.Unconditional.MovingEndFrames.Pullback,
    `JainFirst.Unconditional.MovingEndFrames.Rotations,
    `JainFirst.Unconditional.MovingEndFrames.Assembly,
    `JainFirst.Unconditional.MovingEndFrames.Family,
    `JainFirst.Unconditional.MovingEndFrames.Members,
    `JainFirst.Unconditional.MovingEndFrames.Traces,
    `JainFirst.Unconditional.MovingEndFrames.Original,
    `JainFirst.Unconditional.MovingEndFrames.Negative,
    `JainFirst.Unconditional.MovingEndFrames.Positive,
    `JainFirst.Unconditional.MovingEndFrames.Readout,
    `JainFirst.Unconditional.MovingEndFrames.Increment,
    `JainFirst.Unconditional.MovingEndFrames.Selected]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.NativeInterface.V2.SpatialStripTube.exists_restored_gauge_family,
      `JainFirst.Unconditional.MovingEndFrames.Joint, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.moving_restored_at_positive_neck,
      `JainFirst.Unconditional.MovingEndFrames.Restored, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endClock,
      `JainFirst.Unconditional.MovingEndFrames.Domain, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endClock_smooth,
      `JainFirst.Unconditional.MovingEndFrames.Domain, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endReadout,
      `JainFirst.Unconditional.MovingEndFrames.Domain, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endReadout_smooth,
      `JainFirst.Unconditional.MovingEndFrames.Domain, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_domain,
      `JainFirst.Unconditional.MovingEndFrames.Domain, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endFeatures,
      `JainFirst.Unconditional.MovingEndFrames.Features, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_features,
      `JainFirst.Unconditional.MovingEndFrames.Features, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndBounds,
      `JainFirst.Unconditional.MovingEndFrames.Chart, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart,
      `JainFirst.Unconditional.MovingEndFrames.Chart, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation,
      `JainFirst.Unconditional.MovingEndFrames.Chart, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_chart,
      `JainFirst.Unconditional.MovingEndFrames.Realize, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.attach_end_equation,
      `JainFirst.Unconditional.MovingEndFrames.Attach, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.uniform_end_equations,
      `JainFirst.Unconditional.MovingEndFrames.Uniform, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.end_chartPreglue,
      `JainFirst.Unconditional.MovingEndFrames.Shifts, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.negative_held_cut,
      `JainFirst.Unconditional.MovingEndFrames.Shifts, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.positive_held_cut,
      `JainFirst.Unconditional.MovingEndFrames.Shifts, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.shifted_strip_derivative,
      `JainFirst.Unconditional.MovingEndFrames.MapBounds, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.end_map_bounds,
      `JainFirst.Unconditional.MovingEndFrames.MapBounds, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.reference_sphere_coords,
      `JainFirst.Unconditional.MovingEndFrames.Pullback, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_pullback,
      `JainFirst.Unconditional.MovingEndFrames.Pullback, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTransports,
      `JainFirst.Unconditional.MovingEndFrames.Rotations, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.RotationAt,
      `JainFirst.Unconditional.MovingEndFrames.Rotations, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_rotations,
      `JainFirst.Unconditional.MovingEndFrames.Rotations, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endFrame,
      `JainFirst.Unconditional.MovingEndFrames.Assembly, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.assemble_end,
      `JainFirst.Unconditional.MovingEndFrames.Assembly, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndFamilyAt,
      `JainFirst.Unconditional.MovingEndFrames.Family, "inductive"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_family,
      `JainFirst.Unconditional.MovingEndFrames.Family, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.autonomous_end_bound,
      `JainFirst.Unconditional.MovingEndFrames.Members, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.moving_end_bound,
      `JainFirst.Unconditional.MovingEndFrames.Members, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.reference_end_traces,
      `JainFirst.Unconditional.MovingEndFrames.Traces, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_lower_tangent,
      `JainFirst.Unconditional.MovingEndFrames.Traces, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_upper_tangent,
      `JainFirst.Unconditional.MovingEndFrames.Traces, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.original_family,
      `JainFirst.Unconditional.MovingEndFrames.Original, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.negative_end_frames,
      `JainFirst.Unconditional.MovingEndFrames.Negative, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.positive_end_frames,
      `JainFirst.Unconditional.MovingEndFrames.Positive, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endPhysical,
      `JainFirst.Unconditional.MovingEndFrames.Readout, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endPhysical_smooth,
      `JainFirst.Unconditional.MovingEndFrames.Readout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endPhysical_uniform,
      `JainFirst.Unconditional.MovingEndFrames.Readout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.features_range,
      `JainFirst.Unconditional.MovingEndFrames.Readout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.physical,
      `JainFirst.Unconditional.MovingEndFrames.Readout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endWidth,
      `JainFirst.Unconditional.MovingEndFrames.Increment, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endWidth_pos,
      `JainFirst.Unconditional.MovingEndFrames.Increment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.endWidth_interval,
      `JainFirst.Unconditional.MovingEndFrames.Increment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.end_phase_tails,
      `JainFirst.Unconditional.MovingEndFrames.Increment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.full_ends,
      `JainFirst.Unconditional.MovingEndFrames.Increment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.full_sides,
      `JainFirst.Unconditional.MovingEndFrames.Increment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.anchored,
      `JainFirst.Unconditional.MovingEndFrames.Increment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndChart.fixed_tail,
      `JainFirst.Unconditional.MovingEndFrames.Increment, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.selected_end_frames,
      `JainFirst.Unconditional.MovingEndFrames.Selected, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.selected_end_traces,
      `JainFirst.Unconditional.MovingEndFrames.Selected, "theorem")]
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
    logInfo m!"MOVING_END_FRAMES_AXIOMS {row.compress}"
  logInfo m!"MOVING_END_FRAMES_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
