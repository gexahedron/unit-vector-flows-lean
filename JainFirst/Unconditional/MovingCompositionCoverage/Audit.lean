module

public import JainFirst.Unconditional.MovingCompositionCoverage.Value
import all JainFirst.Unconditional.MovingCompositionCoverage.Value
public import JainFirst.Unconditional.MovingCompositionCoverage.Correction
import all JainFirst.Unconditional.MovingCompositionCoverage.Correction
public import JainFirst.Unconditional.MovingCompositionCoverage.Nearby
import all JainFirst.Unconditional.MovingCompositionCoverage.Nearby
public import JainFirst.Unconditional.MovingCompositionCoverage.Capture
import all JainFirst.Unconditional.MovingCompositionCoverage.Capture
public import JainFirst.Unconditional.MovingCompositionCoverage.Side
import all JainFirst.Unconditional.MovingCompositionCoverage.Side
public import JainFirst.Unconditional.MovingCompositionCoverage.Radius
import all JainFirst.Unconditional.MovingCompositionCoverage.Radius
public import JainFirst.Unconditional.MovingCompositionCoverage.Upper
import all JainFirst.Unconditional.MovingCompositionCoverage.Upper
public import JainFirst.Unconditional.MovingCompositionCoverage.Lower
import all JainFirst.Unconditional.MovingCompositionCoverage.Lower
public import JainFirst.Unconditional.MovingCompositionCoverage.Centre
import all JainFirst.Unconditional.MovingCompositionCoverage.Centre
public import JainFirst.Unconditional.MovingCompositionCoverage.Shift
import all JainFirst.Unconditional.MovingCompositionCoverage.Shift
public import JainFirst.Unconditional.MovingCompositionCoverage.Jets
import all JainFirst.Unconditional.MovingCompositionCoverage.Jets
public import JainFirst.Unconditional.MovingCompositionCoverage.Outer
import all JainFirst.Unconditional.MovingCompositionCoverage.Outer
public import JainFirst.Unconditional.MovingCompositionCoverage.Recovery
import all JainFirst.Unconditional.MovingCompositionCoverage.Recovery
public import JainFirst.Unconditional.MovingCompositionCoverage.Tail
import all JainFirst.Unconditional.MovingCompositionCoverage.Tail
public import JainFirst.Unconditional.MovingCompositionCoverage.Branch
import all JainFirst.Unconditional.MovingCompositionCoverage.Branch
public import JainFirst.Unconditional.MovingCompositionCoverage.Windows
import all JainFirst.Unconditional.MovingCompositionCoverage.Windows
public import JainFirst.Unconditional.MovingCompositionCoverage.Compare
import all JainFirst.Unconditional.MovingCompositionCoverage.Compare
public import JainFirst.Unconditional.MovingCompositionCoverage.Window
import all JainFirst.Unconditional.MovingCompositionCoverage.Window
public import JainFirst.Unconditional.MovingCompositionCoverage.Mass
import all JainFirst.Unconditional.MovingCompositionCoverage.Mass
public import JainFirst.Unconditional.MovingCompositionCoverage.Exhaust
import all JainFirst.Unconditional.MovingCompositionCoverage.Exhaust
public import JainFirst.Unconditional.MovingCompositionCoverage.Density
import all JainFirst.Unconditional.MovingCompositionCoverage.Density
public import JainFirst.Unconditional.MovingCompositionCoverage.Far
import all JainFirst.Unconditional.MovingCompositionCoverage.Far
public import JainFirst.Unconditional.MovingCompositionCoverage.Application
import all JainFirst.Unconditional.MovingCompositionCoverage.Application
import Lean

/-! Audit every declaration used to construct and cover the moving composition tails. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.MovingCompositionCoverage.moving_value_tolerance
#check @JainFirst.Unconditional.MovingCompositionCoverage.SmallCorrection
#check @JainFirst.Unconditional.MovingCompositionCoverage.uniform_correction
#check @JainFirst.Unconditional.MovingCompositionCoverage.moving_nearby_zero
#check @JainFirst.Unconditional.MovingCompositionCoverage.uniform_capture
#check @JainFirst.Unconditional.MovingCompositionCoverage.composition_side_iff
#check @JainFirst.Unconditional.MovingCompositionCoverage.composition_trace_radius
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.upper_trace
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.lower_trace
#check @JainFirst.Unconditional.MovingCompositionCoverage.composition_actual_frame
#check @JainFirst.Unconditional.ContinuationNearbyCoordinates.AmbientTailJets.longitudinal
#check @JainFirst.Unconditional.ContinuationNearbyCoordinates.composition_ambientDifference_memLp
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.outer_jets
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.recovery
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.Captures
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.late_capture
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail.read
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail.unique
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_correction_tail
#check @JainFirst.Unconditional.MovingCompositionCoverage.two_transition_windows
#check @JainFirst.Unconditional.MovingCompositionCoverage.preglue_distance
#check @JainFirst.Unconditional.MovingCompositionCoverage.lower_window
#check @JainFirst.Unconditional.MovingCompositionCoverage.no_residual_mass
#check @JainFirst.Unconditional.MovingCompositionCoverage.two_centres
#check @JainFirst.Unconditional.MovingCompositionCoverage.two_index
#check @JainFirst.Unconditional.MovingCompositionCoverage.two_exhaust
#check @JainFirst.Unconditional.MovingCompositionCoverage.density_of_reading
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.whole_distance
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail.Covers
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail.covers
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition_coverage

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.MovingCompositionCoverage.Value,
    `JainFirst.Unconditional.MovingCompositionCoverage.Correction,
    `JainFirst.Unconditional.MovingCompositionCoverage.Nearby,
    `JainFirst.Unconditional.MovingCompositionCoverage.Capture,
    `JainFirst.Unconditional.MovingCompositionCoverage.Side,
    `JainFirst.Unconditional.MovingCompositionCoverage.Radius,
    `JainFirst.Unconditional.MovingCompositionCoverage.Upper,
    `JainFirst.Unconditional.MovingCompositionCoverage.Lower,
    `JainFirst.Unconditional.MovingCompositionCoverage.Centre,
    `JainFirst.Unconditional.MovingCompositionCoverage.Shift,
    `JainFirst.Unconditional.MovingCompositionCoverage.Jets,
    `JainFirst.Unconditional.MovingCompositionCoverage.Outer,
    `JainFirst.Unconditional.MovingCompositionCoverage.Recovery,
    `JainFirst.Unconditional.MovingCompositionCoverage.Tail,
    `JainFirst.Unconditional.MovingCompositionCoverage.Branch,
    `JainFirst.Unconditional.MovingCompositionCoverage.Windows,
    `JainFirst.Unconditional.MovingCompositionCoverage.Compare,
    `JainFirst.Unconditional.MovingCompositionCoverage.Window,
    `JainFirst.Unconditional.MovingCompositionCoverage.Mass,
    `JainFirst.Unconditional.MovingCompositionCoverage.Exhaust,
    `JainFirst.Unconditional.MovingCompositionCoverage.Density,
    `JainFirst.Unconditional.MovingCompositionCoverage.Far,
    `JainFirst.Unconditional.MovingCompositionCoverage.Application]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.MovingCompositionCoverage.moving_value_tolerance,
      `JainFirst.Unconditional.MovingCompositionCoverage.Value, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.SmallCorrection,
      `JainFirst.Unconditional.MovingCompositionCoverage.Correction, "definition"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.uniform_correction,
      `JainFirst.Unconditional.MovingCompositionCoverage.Correction, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.moving_nearby_zero,
      `JainFirst.Unconditional.MovingCompositionCoverage.Nearby, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.uniform_capture,
      `JainFirst.Unconditional.MovingCompositionCoverage.Capture, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.composition_side_iff,
      `JainFirst.Unconditional.MovingCompositionCoverage.Side, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.composition_trace_radius,
      `JainFirst.Unconditional.MovingCompositionCoverage.Radius, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.upper_trace,
      `JainFirst.Unconditional.MovingCompositionCoverage.Upper, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.lower_trace,
      `JainFirst.Unconditional.MovingCompositionCoverage.Lower, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.composition_actual_frame,
      `JainFirst.Unconditional.MovingCompositionCoverage.Centre, "theorem"),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.AmbientTailJets.longitudinal,
      `JainFirst.Unconditional.MovingCompositionCoverage.Shift, "theorem"),
    (`JainFirst.Unconditional.ContinuationNearbyCoordinates.composition_ambientDifference_memLp,
      `JainFirst.Unconditional.MovingCompositionCoverage.Jets, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.outer_jets,
      `JainFirst.Unconditional.MovingCompositionCoverage.Outer, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.recovery,
      `JainFirst.Unconditional.MovingCompositionCoverage.Recovery, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.Captures,
      `JainFirst.Unconditional.MovingCompositionCoverage.Tail, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.late_capture,
      `JainFirst.Unconditional.MovingCompositionCoverage.Tail, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail,
      `JainFirst.Unconditional.MovingCompositionCoverage.Branch, "inductive"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail.read,
      `JainFirst.Unconditional.MovingCompositionCoverage.Branch, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail.unique,
      `JainFirst.Unconditional.MovingCompositionCoverage.Branch, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_correction_tail,
      `JainFirst.Unconditional.MovingCompositionCoverage.Branch, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.two_transition_windows,
      `JainFirst.Unconditional.MovingCompositionCoverage.Windows, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.preglue_distance,
      `JainFirst.Unconditional.MovingCompositionCoverage.Compare, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.lower_window,
      `JainFirst.Unconditional.MovingCompositionCoverage.Window, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.no_residual_mass,
      `JainFirst.Unconditional.MovingCompositionCoverage.Mass, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.two_centres,
      `JainFirst.Unconditional.MovingCompositionCoverage.Exhaust, "definition"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.two_index,
      `JainFirst.Unconditional.MovingCompositionCoverage.Exhaust, "definition"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.two_exhaust,
      `JainFirst.Unconditional.MovingCompositionCoverage.Exhaust, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionCoverage.density_of_reading,
      `JainFirst.Unconditional.MovingCompositionCoverage.Density, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.whole_distance,
      `JainFirst.Unconditional.MovingCompositionCoverage.Far, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail.Covers,
      `JainFirst.Unconditional.MovingCompositionCoverage.Application, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.CorrectionTail.covers,
      `JainFirst.Unconditional.MovingCompositionCoverage.Application, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition_coverage,
      `JainFirst.Unconditional.MovingCompositionCoverage.Application, "theorem")]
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
    logInfo m!"MOVING_COMPOSITION_COVERAGE_AXIOMS {row.compress}"
  logInfo m!"MOVING_COMPOSITION_COVERAGE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
