module

public import JainFirst.Unconditional.MovingCompositionInverse.Directional
import all JainFirst.Unconditional.MovingCompositionInverse.Directional
public import JainFirst.Unconditional.MovingCompositionInverse.Readout
import all JainFirst.Unconditional.MovingCompositionInverse.Readout
public import JainFirst.Unconditional.MovingCompositionInverse.Reference
import all JainFirst.Unconditional.MovingCompositionInverse.Reference
public import JainFirst.Unconditional.MovingCompositionInverse.Transfer
import all JainFirst.Unconditional.MovingCompositionInverse.Transfer
public import JainFirst.Unconditional.MovingCompositionInverse.Packet
import all JainFirst.Unconditional.MovingCompositionInverse.Packet
public import JainFirst.Unconditional.MovingCompositionInverse.Uniform
import all JainFirst.Unconditional.MovingCompositionInverse.Uniform
public import JainFirst.Unconditional.MovingCompositionInverse.Slope
import all JainFirst.Unconditional.MovingCompositionInverse.Slope
public import JainFirst.Unconditional.MovingCompositionInverse.Exterior
import all JainFirst.Unconditional.MovingCompositionInverse.Exterior
public import JainFirst.Unconditional.MovingCompositionInverse.Point
import all JainFirst.Unconditional.MovingCompositionInverse.Point
public import JainFirst.Unconditional.MovingCompositionInverse.Variation
import all JainFirst.Unconditional.MovingCompositionInverse.Variation
public import JainFirst.Unconditional.MovingCompositionInverse.Component
import all JainFirst.Unconditional.MovingCompositionInverse.Component
public import JainFirst.Unconditional.MovingCompositionInverse.Orders
import all JainFirst.Unconditional.MovingCompositionInverse.Orders
public import JainFirst.Unconditional.MovingCompositionInverse.Restored
import all JainFirst.Unconditional.MovingCompositionInverse.Restored
public import JainFirst.Unconditional.MovingCompositionInverse.Shift
import all JainFirst.Unconditional.MovingCompositionInverse.Shift
public import JainFirst.Unconditional.MovingCompositionInverse.Pieces
import all JainFirst.Unconditional.MovingCompositionInverse.Pieces
public import JainFirst.Unconditional.MovingCompositionInverse.Axes
import all JainFirst.Unconditional.MovingCompositionInverse.Axes
public import JainFirst.Unconditional.MovingCompositionInverse.Stationary
import all JainFirst.Unconditional.MovingCompositionInverse.Stationary
public import JainFirst.Unconditional.MovingCompositionInverse.Field
import all JainFirst.Unconditional.MovingCompositionInverse.Field
public import JainFirst.Unconditional.MovingCompositionInverse.Reader
import all JainFirst.Unconditional.MovingCompositionInverse.Reader
public import JainFirst.Unconditional.MovingCompositionInverse.Frame
import all JainFirst.Unconditional.MovingCompositionInverse.Frame
public import JainFirst.Unconditional.MovingCompositionInverse.Physical
import all JainFirst.Unconditional.MovingCompositionInverse.Physical
public import JainFirst.Unconditional.MovingCompositionInverse.Pointwise
import all JainFirst.Unconditional.MovingCompositionInverse.Pointwise
public import JainFirst.Unconditional.MovingCompositionInverse.Tails
import all JainFirst.Unconditional.MovingCompositionInverse.Tails
public import JainFirst.Unconditional.MovingCompositionInverse.Growing
import all JainFirst.Unconditional.MovingCompositionInverse.Growing
public import JainFirst.Unconditional.MovingCompositionInverse.Differential
import all JainFirst.Unconditional.MovingCompositionInverse.Differential
public import JainFirst.Unconditional.MovingCompositionInverse.Chosen
import all JainFirst.Unconditional.MovingCompositionInverse.Chosen
public import JainFirst.Unconditional.MovingCompositionInverse.Bound
import all JainFirst.Unconditional.MovingCompositionInverse.Bound
public import JainFirst.Unconditional.MovingCompositionInverse.Defect
import all JainFirst.Unconditional.MovingCompositionInverse.Defect
public import JainFirst.Unconditional.MovingCompositionInverse.Spectrum
import all JainFirst.Unconditional.MovingCompositionInverse.Spectrum
public import JainFirst.Unconditional.MovingCompositionInverse.Middle
import all JainFirst.Unconditional.MovingCompositionInverse.Middle
public import JainFirst.Unconditional.MovingCompositionInverse.Pair
import all JainFirst.Unconditional.MovingCompositionInverse.Pair
public import JainFirst.Unconditional.MovingCompositionInverse.Application
import all JainFirst.Unconditional.MovingCompositionInverse.Application
import Lean

/-! Audit the moving composition state inverse on the selected finite carrier, with the original relative parameter and weight. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Pairwise.NativeSelectedContinuationFredholm.moving_state_directional_rightInverse
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_readout
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_reference
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_directional_inverses
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_reference_at_spectra
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_reference_at_packet
#check @JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.uniform_moving_coordinate_bounds
#check @JainFirst.Native.StripAnalysis.perturbed_exterior_defect
#check @JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.moving_exterior_model
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.exact_point_readout
#check @JainFirst.Unconditional.MovingCompositionInverse.clip_two
#check @JainFirst.Unconditional.MovingCompositionInverse.member_variation
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_rigid_component
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.left_boundary
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.right_boundary
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.middle_boundary
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.left_coefficient
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.right_coefficient
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.neck
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.neck_eq
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.restored
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.comparisonModel
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.actual_readout
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.left_clock
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.right_clock
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.actual_splice
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.variation
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.left_variation
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.right_variation
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.left_model
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.right_model
#check @JainFirst.Unconditional.MovingCompositionInverse.plane_image
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart
#check @JainFirst.Unconditional.MovingCompositionInverse.reframe
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.planes
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.at_zero
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.origin_inv
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.field
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.field_smooth
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.stationary_smooth
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.field_eq
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.basis
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.stationary_eq
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.stationary
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.field_control
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.readout_invertible
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.compact_readout
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.coordinates
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.toModel
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.fromModel
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.frame
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.invertible
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.centre_value
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.centre_frame
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.trace
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.principal
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.potential
#check @JainFirst.Unconditional.MovingCompositionInverse.NeckChart.pointwise
#check @JainFirst.Unconditional.MovingCompositionInverse.growing_coordinates
#check @JainFirst.Unconditional.MovingCompositionInverse.growing_small
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.actual_vertical
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.centre_tube
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.regionSmall
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.chosen
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.central_bound
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.central_defect
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.middle_spectrum
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.central_model
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.InverseAt
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.inverse_mono
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.pair_inverse
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition_inverse

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.MovingCompositionInverse.Directional,
    `JainFirst.Unconditional.MovingCompositionInverse.Readout,
    `JainFirst.Unconditional.MovingCompositionInverse.Reference,
    `JainFirst.Unconditional.MovingCompositionInverse.Transfer,
    `JainFirst.Unconditional.MovingCompositionInverse.Packet,
    `JainFirst.Unconditional.MovingCompositionInverse.Uniform,
    `JainFirst.Unconditional.MovingCompositionInverse.Slope,
    `JainFirst.Unconditional.MovingCompositionInverse.Exterior,
    `JainFirst.Unconditional.MovingCompositionInverse.Point,
    `JainFirst.Unconditional.MovingCompositionInverse.Variation,
    `JainFirst.Unconditional.MovingCompositionInverse.Component,
    `JainFirst.Unconditional.MovingCompositionInverse.Orders,
    `JainFirst.Unconditional.MovingCompositionInverse.Restored,
    `JainFirst.Unconditional.MovingCompositionInverse.Shift,
    `JainFirst.Unconditional.MovingCompositionInverse.Pieces,
    `JainFirst.Unconditional.MovingCompositionInverse.Axes,
    `JainFirst.Unconditional.MovingCompositionInverse.Stationary,
    `JainFirst.Unconditional.MovingCompositionInverse.Field,
    `JainFirst.Unconditional.MovingCompositionInverse.Reader,
    `JainFirst.Unconditional.MovingCompositionInverse.Frame,
    `JainFirst.Unconditional.MovingCompositionInverse.Physical,
    `JainFirst.Unconditional.MovingCompositionInverse.Pointwise,
    `JainFirst.Unconditional.MovingCompositionInverse.Tails,
    `JainFirst.Unconditional.MovingCompositionInverse.Growing,
    `JainFirst.Unconditional.MovingCompositionInverse.Differential,
    `JainFirst.Unconditional.MovingCompositionInverse.Chosen,
    `JainFirst.Unconditional.MovingCompositionInverse.Bound,
    `JainFirst.Unconditional.MovingCompositionInverse.Defect,
    `JainFirst.Unconditional.MovingCompositionInverse.Spectrum,
    `JainFirst.Unconditional.MovingCompositionInverse.Middle,
    `JainFirst.Unconditional.MovingCompositionInverse.Pair,
    `JainFirst.Unconditional.MovingCompositionInverse.Application]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.moving_state_directional_rightInverse,
      `JainFirst.Unconditional.MovingCompositionInverse.Directional, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_readout,
      `JainFirst.Unconditional.MovingCompositionInverse.Readout, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_reference,
      `JainFirst.Unconditional.MovingCompositionInverse.Reference, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_directional_inverses,
      `JainFirst.Unconditional.MovingCompositionInverse.Transfer, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_reference_at_spectra,
      `JainFirst.Unconditional.MovingCompositionInverse.Packet, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.moving_reference_at_packet,
      `JainFirst.Unconditional.MovingCompositionInverse.Packet, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.uniform_moving_coordinate_bounds,
      `JainFirst.Unconditional.MovingCompositionInverse.Uniform, "theorem"),
    (`JainFirst.Native.StripAnalysis.perturbed_exterior_defect,
      `JainFirst.Unconditional.MovingCompositionInverse.Slope, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.moving_exterior_model,
      `JainFirst.Unconditional.MovingCompositionInverse.Exterior, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.exact_point_readout,
      `JainFirst.Unconditional.MovingCompositionInverse.Point, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.clip_two,
      `JainFirst.Unconditional.MovingCompositionInverse.Variation, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.member_variation,
      `JainFirst.Unconditional.MovingCompositionInverse.Variation, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_rigid_component,
      `JainFirst.Unconditional.MovingCompositionInverse.Component, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.left_boundary,
      `JainFirst.Unconditional.MovingCompositionInverse.Orders, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.right_boundary,
      `JainFirst.Unconditional.MovingCompositionInverse.Orders, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.middle_boundary,
      `JainFirst.Unconditional.MovingCompositionInverse.Orders, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.left_coefficient,
      `JainFirst.Unconditional.MovingCompositionInverse.Orders, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.right_coefficient,
      `JainFirst.Unconditional.MovingCompositionInverse.Orders, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.neck,
      `JainFirst.Unconditional.MovingCompositionInverse.Restored, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.neck_eq,
      `JainFirst.Unconditional.MovingCompositionInverse.Restored, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.restored,
      `JainFirst.Unconditional.MovingCompositionInverse.Restored, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.comparisonModel,
      `JainFirst.Unconditional.MovingCompositionInverse.Restored, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.actual_readout,
      `JainFirst.Unconditional.MovingCompositionInverse.Restored, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.left_clock,
      `JainFirst.Unconditional.MovingCompositionInverse.Restored, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.right_clock,
      `JainFirst.Unconditional.MovingCompositionInverse.Restored, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.actual_splice,
      `JainFirst.Unconditional.MovingCompositionInverse.Restored, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.variation,
      `JainFirst.Unconditional.MovingCompositionInverse.Shift, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.left_variation,
      `JainFirst.Unconditional.MovingCompositionInverse.Shift, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.right_variation,
      `JainFirst.Unconditional.MovingCompositionInverse.Shift, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.left_model,
      `JainFirst.Unconditional.MovingCompositionInverse.Pieces, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.right_model,
      `JainFirst.Unconditional.MovingCompositionInverse.Pieces, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.plane_image,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "inductive"),
    (`JainFirst.Unconditional.MovingCompositionInverse.reframe,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "definition"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.planes,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "definition"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.at_zero,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.origin_inv,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.field,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "definition"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.field_smooth,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.stationary_smooth,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.field_eq,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.basis,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "definition"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.stationary_eq,
      `JainFirst.Unconditional.MovingCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.stationary,
      `JainFirst.Unconditional.MovingCompositionInverse.Stationary, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.field_control,
      `JainFirst.Unconditional.MovingCompositionInverse.Field, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.readout_invertible,
      `JainFirst.Unconditional.MovingCompositionInverse.Reader, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.compact_readout,
      `JainFirst.Unconditional.MovingCompositionInverse.Reader, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.coordinates,
      `JainFirst.Unconditional.MovingCompositionInverse.Frame, "definition"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.toModel,
      `JainFirst.Unconditional.MovingCompositionInverse.Frame, "definition"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.fromModel,
      `JainFirst.Unconditional.MovingCompositionInverse.Frame, "definition"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.frame,
      `JainFirst.Unconditional.MovingCompositionInverse.Frame, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.invertible,
      `JainFirst.Unconditional.MovingCompositionInverse.Frame, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.centre_value,
      `JainFirst.Unconditional.MovingCompositionInverse.Frame, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.centre_frame,
      `JainFirst.Unconditional.MovingCompositionInverse.Frame, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.trace,
      `JainFirst.Unconditional.MovingCompositionInverse.Frame, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.principal,
      `JainFirst.Unconditional.MovingCompositionInverse.Physical, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.potential,
      `JainFirst.Unconditional.MovingCompositionInverse.Physical, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.NeckChart.pointwise,
      `JainFirst.Unconditional.MovingCompositionInverse.Pointwise, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.growing_coordinates,
      `JainFirst.Unconditional.MovingCompositionInverse.Tails, "theorem"),
    (`JainFirst.Unconditional.MovingCompositionInverse.growing_small,
      `JainFirst.Unconditional.MovingCompositionInverse.Growing, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.actual_vertical,
      `JainFirst.Unconditional.MovingCompositionInverse.Differential, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.centre_tube,
      `JainFirst.Unconditional.MovingCompositionInverse.Chosen, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.regionSmall,
      `JainFirst.Unconditional.MovingCompositionInverse.Chosen, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.chosen,
      `JainFirst.Unconditional.MovingCompositionInverse.Chosen, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.central_bound,
      `JainFirst.Unconditional.MovingCompositionInverse.Bound, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.central_defect,
      `JainFirst.Unconditional.MovingCompositionInverse.Defect, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.middle_spectrum,
      `JainFirst.Unconditional.MovingCompositionInverse.Spectrum, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.central_model,
      `JainFirst.Unconditional.MovingCompositionInverse.Middle, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.InverseAt,
      `JainFirst.Unconditional.MovingCompositionInverse.Pair, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.inverse_mono,
      `JainFirst.Unconditional.MovingCompositionInverse.Pair, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.MovingFrames.pair_inverse,
      `JainFirst.Unconditional.MovingCompositionInverse.Pair, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition_inverse,
      `JainFirst.Unconditional.MovingCompositionInverse.Application, "theorem")]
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
    logInfo m!"MOVING_COMPOSITION_INVERSE_AXIOMS {row.compress}"
  logInfo m!"MOVING_COMPOSITION_INVERSE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
