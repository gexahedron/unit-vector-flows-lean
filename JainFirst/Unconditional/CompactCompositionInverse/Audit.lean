module

public import JainFirst.Unconditional.CompactCompositionInverse.TwoSided
import all JainFirst.Unconditional.CompactCompositionInverse.TwoSided
public import JainFirst.Unconditional.CompactCompositionInverse.Patches
import all JainFirst.Unconditional.CompactCompositionInverse.Patches
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
import all JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.CompactCompositionInverse.Models
import all JainFirst.Unconditional.CompactCompositionInverse.Models
public import JainFirst.Unconditional.CompactCompositionInverse.Directional
import all JainFirst.Unconditional.CompactCompositionInverse.Directional
public import JainFirst.Unconditional.CompactCompositionInverse.JointChart
import all JainFirst.Unconditional.CompactCompositionInverse.JointChart
public import JainFirst.Unconditional.CompactCompositionInverse.Selection
import all JainFirst.Unconditional.CompactCompositionInverse.Selection
public import JainFirst.Unconditional.CompactCompositionInverse.Original
import all JainFirst.Unconditional.CompactCompositionInverse.Original
public import JainFirst.Unconditional.CompactCompositionInverse.Translation
import all JainFirst.Unconditional.CompactCompositionInverse.Translation
public import JainFirst.Unconditional.CompactCompositionInverse.Uniform
import all JainFirst.Unconditional.CompactCompositionInverse.Uniform
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
import all JainFirst.Unconditional.CompactCompositionInverse.Frozen
public import JainFirst.Unconditional.CompactCompositionInverse.Covariance
import all JainFirst.Unconditional.CompactCompositionInverse.Covariance
public import JainFirst.Unconditional.CompactCompositionInverse.Slope
import all JainFirst.Unconditional.CompactCompositionInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Traces
import all JainFirst.Unconditional.CompactCompositionInverse.Traces
public import JainFirst.Unconditional.CompactCompositionInverse.Exterior
import all JainFirst.Unconditional.CompactCompositionInverse.Exterior
public import JainFirst.Unconditional.CompactCompositionInverse.CompactExterior
import all JainFirst.Unconditional.CompactCompositionInverse.CompactExterior
public import JainFirst.Unconditional.CompactCompositionInverse.Stationary
import all JainFirst.Unconditional.CompactCompositionInverse.Stationary
public import JainFirst.Unconditional.CompactCompositionInverse.Axes
import all JainFirst.Unconditional.CompactCompositionInverse.Axes
public import JainFirst.Unconditional.CompactCompositionInverse.Planes
import all JainFirst.Unconditional.CompactCompositionInverse.Planes
public import JainFirst.Unconditional.CompactCompositionInverse.MiddleJets
import all JainFirst.Unconditional.CompactCompositionInverse.MiddleJets
public import JainFirst.Unconditional.CompactCompositionInverse.AxisJets
import all JainFirst.Unconditional.CompactCompositionInverse.AxisJets
public import JainFirst.Unconditional.CompactCompositionInverse.Parameter
import all JainFirst.Unconditional.CompactCompositionInverse.Parameter
public import JainFirst.Unconditional.CompactCompositionInverse.Variation
import all JainFirst.Unconditional.CompactCompositionInverse.Variation
public import JainFirst.Unconditional.CompactCompositionInverse.Formula
import all JainFirst.Unconditional.CompactCompositionInverse.Formula
public import JainFirst.Unconditional.CompactCompositionInverse.Estimate
import all JainFirst.Unconditional.CompactCompositionInverse.Estimate
public import JainFirst.Unconditional.CompactCompositionInverse.Undo
import all JainFirst.Unconditional.CompactCompositionInverse.Undo
public import JainFirst.Unconditional.CompactCompositionInverse.Physical
import all JainFirst.Unconditional.CompactCompositionInverse.Physical
public import JainFirst.Unconditional.CompactCompositionInverse.Boundary
import all JainFirst.Unconditional.CompactCompositionInverse.Boundary
public import JainFirst.Unconditional.CompactCompositionInverse.Reader
import all JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
import all JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen
import all JainFirst.Unconditional.CompactCompositionInverse.Chosen
public import JainFirst.Unconditional.CompactCompositionInverse.CommonBound
import all JainFirst.Unconditional.CompactCompositionInverse.CommonBound
public import JainFirst.Unconditional.CompactCompositionInverse.Field
import all JainFirst.Unconditional.CompactCompositionInverse.Field
public import JainFirst.Unconditional.CompactCompositionInverse.Pointwise
import all JainFirst.Unconditional.CompactCompositionInverse.Pointwise
public import JainFirst.Unconditional.CompactCompositionInverse.Defect
import all JainFirst.Unconditional.CompactCompositionInverse.Defect
public import JainFirst.Unconditional.CompactCompositionInverse.Middle
import all JainFirst.Unconditional.CompactCompositionInverse.Middle
public import JainFirst.Unconditional.CompactCompositionInverse.Pair
import all JainFirst.Unconditional.CompactCompositionInverse.Pair
public import JainFirst.Unconditional.CompactCompositionInverse.Weights
import all JainFirst.Unconditional.CompactCompositionInverse.Weights
public import JainFirst.Unconditional.CompactCompositionInverse.Components
import all JainFirst.Unconditional.CompactCompositionInverse.Components
public import JainFirst.Unconditional.CompactCompositionInverse.Finite
import all JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionInverse.Endpoints
import all JainFirst.Unconditional.CompactCompositionInverse.Endpoints
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
import all JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactCompositionInverse.Three
import all JainFirst.Unconditional.CompactCompositionInverse.Three
import Lean

/-! Audit the two-sided inverse for the three original compact composition families, including all private declarations. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Native.StripAnalysis.fixedWeight_splice_inverse
#check @JainFirst.Native.StripAnalysis.SplicePatch
#check @JainFirst.Native.StripAnalysis.splice_cutoffs
#check @JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.stateSymbol
#check @JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.derivative
#check @JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.stateSymbol_ae
#check @JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.stateSymbol_ds
#check @JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.physicalSymbol
#check @JainFirst.Native.StripAnalysis.SpliceModel
#check @JainFirst.Native.StripAnalysis.inverse_of_spliceModels
#check @JainFirst.Native.StripAnalysis.directional_inverse_of_index_zero
#check @JainFirst.Native.StripAnalysis.directional_longitudinal
#check @JainFirst.Native.StripAnalysis.stationary_weighted_model
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_compact_index_and_readout
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_named_index_and_readout
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_named_index_and_readout
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.RigidComponent
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_rigid_components
#check @JainFirst.NativeInterface.V2.SpatialStripTube.translated_first_jet
#check @JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.uniform_composition_coordinate_bounds
#check @JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.referenceJet
#check @JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exterior_covariance
#check @JainFirst.Native.StripAnalysis.variable_exterior_weight
#check @JainFirst.Native.StripAnalysis.exterior_symbol_defect
#check @JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.shifted_lower_planes
#check @JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.shifted_upper_planes
#check @JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exterior_model
#check @JainFirst.Unconditional.CompactCompositionInverse.neck
#check @JainFirst.Unconditional.CompactCompositionInverse.neck_eq
#check @JainFirst.Unconditional.CompactCompositionInverse.restored
#check @JainFirst.Unconditional.CompactCompositionInverse.Model
#check @JainFirst.Unconditional.CompactCompositionInverse.First
#check @JainFirst.Unconditional.CompactCompositionInverse.Last
#check @JainFirst.Unconditional.CompactCompositionInverse.first_model
#check @JainFirst.Unconditional.CompactCompositionInverse.last_model
#check @JainFirst.Unconditional.CompactCompositionInverse.stationary_coefficient
#check @JainFirst.Unconditional.CompactCompositionInverse.stationary_at_chord
#check @JainFirst.Unconditional.CompactCompositionInverse.linear_image
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart
#check @JainFirst.Unconditional.CompactCompositionInverse.in_model
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.at_zero
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.origin_inv
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.field
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.field_smooth
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.stationary_smooth
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.field_eq
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.basis
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.stationary_eq
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.flow_origin
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.frame_origin
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.planes
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.stationary
#check @JainFirst.Unconditional.CompactCompositionInverse.middle_coordinates
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.read
#check @JainFirst.Unconditional.CompactCompositionInverse.middle_small
#check @JainFirst.Unconditional.CompactCompositionInverse.compact_parameter_limit
#check @JainFirst.Unconditional.CompactCompositionInverse.vertical_limit
#check @JainFirst.Unconditional.CompactCompositionInverse.baseline
#check @JainFirst.Unconditional.CompactCompositionInverse.clock_zero
#check @JainFirst.Unconditional.CompactCompositionInverse.windowTime
#check @JainFirst.Unconditional.CompactCompositionInverse.feature_time
#check @JainFirst.Unconditional.CompactCompositionInverse.variation_limit
#check @JainFirst.Native.StripAnalysis.middle_operator_formula
#check @JainFirst.Native.StripAnalysis.middle_defect_bound
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.coordinates
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.toModel
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.fromModel
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.closed_derivative
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.undone
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.frame
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.invertible
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.principal
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.potential
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.centre_value
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.centre_frame
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.centre_transition
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.lower_planes
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.upper_planes
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.readout_invertible
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.compact_readout
#check @JainFirst.Unconditional.CompactCompositionInverse.Controlled
#check @JainFirst.Unconditional.CompactCompositionInverse.control_from_compact
#check @JainFirst.Unconditional.CompactCompositionInverse.flow_selected
#check @JainFirst.Unconditional.CompactCompositionInverse.atChord
#check @JainFirst.Unconditional.CompactCompositionInverse.localTube
#check @JainFirst.Unconditional.CompactCompositionInverse.tube_map
#check @JainFirst.Unconditional.CompactCompositionInverse.localTube_value
#check @JainFirst.Unconditional.CompactCompositionInverse.centre_small
#check @JainFirst.Unconditional.CompactCompositionInverse.control_middle
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.field_control
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.pointwise
#check @JainFirst.Unconditional.CompactCompositionInverse.middle_defect
#check @JainFirst.Unconditional.CompactCompositionInverse.central_model
#check @JainFirst.Unconditional.CompactCompositionInverse.InverseAt
#check @JainFirst.Unconditional.CompactCompositionInverse.inverse_mono
#check @JainFirst.Unconditional.CompactCompositionInverse.pair_inverse
#check @JainFirst.Unconditional.CompactCompositionInverse.Weights
#check @JainFirst.Unconditional.CompactCompositionInverse.weights_eventually
#check @JainFirst.Unconditional.CompactCompositionInverse.Regular
#check @JainFirst.Unconditional.CompactCompositionInverse.residual_regular
#check @JainFirst.Unconditional.CompactCompositionInverse.RegularAt
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleWeight
#check @JainFirst.Unconditional.CompactCompositionInverse.BaseWeight
#check @JainFirst.Unconditional.CompactCompositionInverse.residual_both
#check @JainFirst.Unconditional.CompactCompositionInverse.Carrier
#check @JainFirst.Unconditional.CompactCompositionInverse.actual
#check @JainFirst.Unconditional.CompactCompositionInverse.rigid_inverse
#check @JainFirst.Unconditional.CompactCompositionInverse.Uniform
#check @JainFirst.Unconditional.CompactCompositionInverse.common_inverse
#check @JainFirst.Unconditional.CompactCompositionInverse.Endpoint
#check @JainFirst.Unconditional.CompactCompositionInverse.ordinary_endpoint
#check @JainFirst.Unconditional.CompactCompositionInverse.selected_endpoint
#check @JainFirst.Unconditional.CompactCompositionInverse.image_endpoint
#check @JainFirst.Unconditional.CompactCompositionInverse.Supplied
#check @JainFirst.Unconditional.CompactCompositionInverse.paper_endpoints
#check @JainFirst.Unconditional.CompactCompositionInverse.Members
#check @JainFirst.Unconditional.CompactCompositionInverse.members_residual
#check @JainFirst.Unconditional.CompactCompositionInverse.six_members
#check @JainFirst.Unconditional.CompactCompositionInverse.selected_compact_composition_inverse

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactCompositionInverse.TwoSided,
    `JainFirst.Unconditional.CompactCompositionInverse.Patches,
    `JainFirst.Unconditional.CompactCompositionInverse.Derivative,
    `JainFirst.Unconditional.CompactCompositionInverse.Models,
    `JainFirst.Unconditional.CompactCompositionInverse.Directional,
    `JainFirst.Unconditional.CompactCompositionInverse.JointChart,
    `JainFirst.Unconditional.CompactCompositionInverse.Selection,
    `JainFirst.Unconditional.CompactCompositionInverse.Original,
    `JainFirst.Unconditional.CompactCompositionInverse.Translation,
    `JainFirst.Unconditional.CompactCompositionInverse.Uniform,
    `JainFirst.Unconditional.CompactCompositionInverse.Frozen,
    `JainFirst.Unconditional.CompactCompositionInverse.Covariance,
    `JainFirst.Unconditional.CompactCompositionInverse.Slope,
    `JainFirst.Unconditional.CompactCompositionInverse.Traces,
    `JainFirst.Unconditional.CompactCompositionInverse.Exterior,
    `JainFirst.Unconditional.CompactCompositionInverse.CompactExterior,
    `JainFirst.Unconditional.CompactCompositionInverse.Stationary,
    `JainFirst.Unconditional.CompactCompositionInverse.Axes,
    `JainFirst.Unconditional.CompactCompositionInverse.Planes,
    `JainFirst.Unconditional.CompactCompositionInverse.MiddleJets,
    `JainFirst.Unconditional.CompactCompositionInverse.AxisJets,
    `JainFirst.Unconditional.CompactCompositionInverse.Parameter,
    `JainFirst.Unconditional.CompactCompositionInverse.Variation,
    `JainFirst.Unconditional.CompactCompositionInverse.Formula,
    `JainFirst.Unconditional.CompactCompositionInverse.Estimate,
    `JainFirst.Unconditional.CompactCompositionInverse.Undo,
    `JainFirst.Unconditional.CompactCompositionInverse.Physical,
    `JainFirst.Unconditional.CompactCompositionInverse.Boundary,
    `JainFirst.Unconditional.CompactCompositionInverse.Reader,
    `JainFirst.Unconditional.CompactCompositionInverse.Control,
    `JainFirst.Unconditional.CompactCompositionInverse.Chosen,
    `JainFirst.Unconditional.CompactCompositionInverse.CommonBound,
    `JainFirst.Unconditional.CompactCompositionInverse.Field,
    `JainFirst.Unconditional.CompactCompositionInverse.Pointwise,
    `JainFirst.Unconditional.CompactCompositionInverse.Defect,
    `JainFirst.Unconditional.CompactCompositionInverse.Middle,
    `JainFirst.Unconditional.CompactCompositionInverse.Pair,
    `JainFirst.Unconditional.CompactCompositionInverse.Weights,
    `JainFirst.Unconditional.CompactCompositionInverse.Components,
    `JainFirst.Unconditional.CompactCompositionInverse.Finite,
    `JainFirst.Unconditional.CompactCompositionInverse.Endpoints,
    `JainFirst.Unconditional.CompactCompositionInverse.Packet,
    `JainFirst.Unconditional.CompactCompositionInverse.Three]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Native.StripAnalysis.fixedWeight_splice_inverse,
      `JainFirst.Unconditional.CompactCompositionInverse.TwoSided, "theorem"),
    (`JainFirst.Native.StripAnalysis.SplicePatch,
      `JainFirst.Unconditional.CompactCompositionInverse.Patches, "inductive"),
    (`JainFirst.Native.StripAnalysis.splice_cutoffs,
      `JainFirst.Unconditional.CompactCompositionInverse.Patches, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.stateSymbol,
      `JainFirst.Unconditional.CompactCompositionInverse.Derivative, "definition"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.derivative,
      `JainFirst.Unconditional.CompactCompositionInverse.Derivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.stateSymbol_ae,
      `JainFirst.Unconditional.CompactCompositionInverse.Derivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.stateSymbol_ds,
      `JainFirst.Unconditional.CompactCompositionInverse.Derivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.physicalSymbol,
      `JainFirst.Unconditional.CompactCompositionInverse.Derivative, "theorem"),
    (`JainFirst.Native.StripAnalysis.SpliceModel,
      `JainFirst.Unconditional.CompactCompositionInverse.Models, "inductive"),
    (`JainFirst.Native.StripAnalysis.inverse_of_spliceModels,
      `JainFirst.Unconditional.CompactCompositionInverse.Models, "theorem"),
    (`JainFirst.Native.StripAnalysis.directional_inverse_of_index_zero,
      `JainFirst.Unconditional.CompactCompositionInverse.Directional, "theorem"),
    (`JainFirst.Native.StripAnalysis.directional_longitudinal,
      `JainFirst.Unconditional.CompactCompositionInverse.Directional, "theorem"),
    (`JainFirst.Native.StripAnalysis.stationary_weighted_model,
      `JainFirst.Unconditional.CompactCompositionInverse.Directional, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_compact_index_and_readout,
      `JainFirst.Unconditional.CompactCompositionInverse.JointChart, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.exists_named_index_and_readout,
      `JainFirst.Unconditional.CompactCompositionInverse.Selection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_named_index_and_readout,
      `JainFirst.Unconditional.CompactCompositionInverse.Selection, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.RigidComponent,
      `JainFirst.Unconditional.CompactCompositionInverse.Original, "inductive"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.residual_rigid_components,
      `JainFirst.Unconditional.CompactCompositionInverse.Original, "theorem"),
    (`JainFirst.NativeInterface.V2.SpatialStripTube.translated_first_jet,
      `JainFirst.Unconditional.CompactCompositionInverse.Translation, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.uniform_composition_coordinate_bounds,
      `JainFirst.Unconditional.CompactCompositionInverse.Uniform, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.referenceJet,
      `JainFirst.Unconditional.CompactCompositionInverse.Frozen, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exterior_covariance,
      `JainFirst.Unconditional.CompactCompositionInverse.Covariance, "theorem"),
    (`JainFirst.Native.StripAnalysis.variable_exterior_weight,
      `JainFirst.Unconditional.CompactCompositionInverse.Slope, "theorem"),
    (`JainFirst.Native.StripAnalysis.exterior_symbol_defect,
      `JainFirst.Unconditional.CompactCompositionInverse.Slope, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.shifted_lower_planes,
      `JainFirst.Unconditional.CompactCompositionInverse.Traces, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.shifted_upper_planes,
      `JainFirst.Unconditional.CompactCompositionInverse.Traces, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.exterior_model,
      `JainFirst.Unconditional.CompactCompositionInverse.Exterior, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.neck,
      `JainFirst.Unconditional.CompactCompositionInverse.CompactExterior, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.neck_eq,
      `JainFirst.Unconditional.CompactCompositionInverse.CompactExterior, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.restored,
      `JainFirst.Unconditional.CompactCompositionInverse.CompactExterior, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Model,
      `JainFirst.Unconditional.CompactCompositionInverse.CompactExterior, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.First,
      `JainFirst.Unconditional.CompactCompositionInverse.CompactExterior, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Last,
      `JainFirst.Unconditional.CompactCompositionInverse.CompactExterior, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.first_model,
      `JainFirst.Unconditional.CompactCompositionInverse.CompactExterior, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.last_model,
      `JainFirst.Unconditional.CompactCompositionInverse.CompactExterior, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.stationary_coefficient,
      `JainFirst.Unconditional.CompactCompositionInverse.Stationary, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.stationary_at_chord,
      `JainFirst.Unconditional.CompactCompositionInverse.Stationary, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.linear_image,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "inductive"),
    (`JainFirst.Unconditional.CompactCompositionInverse.in_model,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.at_zero,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.origin_inv,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.field,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.field_smooth,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.stationary_smooth,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.field_eq,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.basis,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.stationary_eq,
      `JainFirst.Unconditional.CompactCompositionInverse.Axes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.flow_origin,
      `JainFirst.Unconditional.CompactCompositionInverse.Planes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.frame_origin,
      `JainFirst.Unconditional.CompactCompositionInverse.Planes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.planes,
      `JainFirst.Unconditional.CompactCompositionInverse.Planes, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.stationary,
      `JainFirst.Unconditional.CompactCompositionInverse.Planes, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.middle_coordinates,
      `JainFirst.Unconditional.CompactCompositionInverse.MiddleJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.read,
      `JainFirst.Unconditional.CompactCompositionInverse.AxisJets, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.middle_small,
      `JainFirst.Unconditional.CompactCompositionInverse.AxisJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.compact_parameter_limit,
      `JainFirst.Unconditional.CompactCompositionInverse.Parameter, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.vertical_limit,
      `JainFirst.Unconditional.CompactCompositionInverse.Parameter, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.baseline,
      `JainFirst.Unconditional.CompactCompositionInverse.Variation, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.clock_zero,
      `JainFirst.Unconditional.CompactCompositionInverse.Variation, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.windowTime,
      `JainFirst.Unconditional.CompactCompositionInverse.Variation, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.feature_time,
      `JainFirst.Unconditional.CompactCompositionInverse.Variation, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.variation_limit,
      `JainFirst.Unconditional.CompactCompositionInverse.Variation, "theorem"),
    (`JainFirst.Native.StripAnalysis.middle_operator_formula,
      `JainFirst.Unconditional.CompactCompositionInverse.Formula, "theorem"),
    (`JainFirst.Native.StripAnalysis.middle_defect_bound,
      `JainFirst.Unconditional.CompactCompositionInverse.Estimate, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.coordinates,
      `JainFirst.Unconditional.CompactCompositionInverse.Undo, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.toModel,
      `JainFirst.Unconditional.CompactCompositionInverse.Undo, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.fromModel,
      `JainFirst.Unconditional.CompactCompositionInverse.Undo, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.closed_derivative,
      `JainFirst.Unconditional.CompactCompositionInverse.Undo, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.undone,
      `JainFirst.Unconditional.CompactCompositionInverse.Undo, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.frame,
      `JainFirst.Unconditional.CompactCompositionInverse.Undo, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.invertible,
      `JainFirst.Unconditional.CompactCompositionInverse.Undo, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.principal,
      `JainFirst.Unconditional.CompactCompositionInverse.Physical, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.potential,
      `JainFirst.Unconditional.CompactCompositionInverse.Physical, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.centre_value,
      `JainFirst.Unconditional.CompactCompositionInverse.Boundary, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.centre_frame,
      `JainFirst.Unconditional.CompactCompositionInverse.Boundary, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.centre_transition,
      `JainFirst.Unconditional.CompactCompositionInverse.Boundary, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.lower_planes,
      `JainFirst.Unconditional.CompactCompositionInverse.Boundary, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.upper_planes,
      `JainFirst.Unconditional.CompactCompositionInverse.Boundary, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.readout_invertible,
      `JainFirst.Unconditional.CompactCompositionInverse.Reader, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.compact_readout,
      `JainFirst.Unconditional.CompactCompositionInverse.Reader, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Controlled,
      `JainFirst.Unconditional.CompactCompositionInverse.Control, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.control_from_compact,
      `JainFirst.Unconditional.CompactCompositionInverse.Control, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.flow_selected,
      `JainFirst.Unconditional.CompactCompositionInverse.Chosen, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.atChord,
      `JainFirst.Unconditional.CompactCompositionInverse.Chosen, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.localTube,
      `JainFirst.Unconditional.CompactCompositionInverse.Chosen, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.tube_map,
      `JainFirst.Unconditional.CompactCompositionInverse.Chosen, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.localTube_value,
      `JainFirst.Unconditional.CompactCompositionInverse.Chosen, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.centre_small,
      `JainFirst.Unconditional.CompactCompositionInverse.Chosen, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.control_middle,
      `JainFirst.Unconditional.CompactCompositionInverse.CommonBound, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.field_control,
      `JainFirst.Unconditional.CompactCompositionInverse.Field, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.pointwise,
      `JainFirst.Unconditional.CompactCompositionInverse.Pointwise, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.middle_defect,
      `JainFirst.Unconditional.CompactCompositionInverse.Defect, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.central_model,
      `JainFirst.Unconditional.CompactCompositionInverse.Middle, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.InverseAt,
      `JainFirst.Unconditional.CompactCompositionInverse.Pair, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.inverse_mono,
      `JainFirst.Unconditional.CompactCompositionInverse.Pair, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.pair_inverse,
      `JainFirst.Unconditional.CompactCompositionInverse.Pair, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Weights,
      `JainFirst.Unconditional.CompactCompositionInverse.Weights, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.weights_eventually,
      `JainFirst.Unconditional.CompactCompositionInverse.Weights, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Regular,
      `JainFirst.Unconditional.CompactCompositionInverse.Components, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.residual_regular,
      `JainFirst.Unconditional.CompactCompositionInverse.Components, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.RegularAt,
      `JainFirst.Unconditional.CompactCompositionInverse.Finite, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleWeight,
      `JainFirst.Unconditional.CompactCompositionInverse.Finite, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.BaseWeight,
      `JainFirst.Unconditional.CompactCompositionInverse.Finite, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.residual_both,
      `JainFirst.Unconditional.CompactCompositionInverse.Finite, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Carrier,
      `JainFirst.Unconditional.CompactCompositionInverse.Finite, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.actual,
      `JainFirst.Unconditional.CompactCompositionInverse.Finite, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.rigid_inverse,
      `JainFirst.Unconditional.CompactCompositionInverse.Finite, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Uniform,
      `JainFirst.Unconditional.CompactCompositionInverse.Finite, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.common_inverse,
      `JainFirst.Unconditional.CompactCompositionInverse.Finite, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Endpoint,
      `JainFirst.Unconditional.CompactCompositionInverse.Endpoints, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.ordinary_endpoint,
      `JainFirst.Unconditional.CompactCompositionInverse.Endpoints, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.selected_endpoint,
      `JainFirst.Unconditional.CompactCompositionInverse.Endpoints, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.image_endpoint,
      `JainFirst.Unconditional.CompactCompositionInverse.Endpoints, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Supplied,
      `JainFirst.Unconditional.CompactCompositionInverse.Packet, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.paper_endpoints,
      `JainFirst.Unconditional.CompactCompositionInverse.Packet, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.Members,
      `JainFirst.Unconditional.CompactCompositionInverse.Three, "definition"),
    (`JainFirst.Unconditional.CompactCompositionInverse.members_residual,
      `JainFirst.Unconditional.CompactCompositionInverse.Three, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.six_members,
      `JainFirst.Unconditional.CompactCompositionInverse.Three, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.selected_compact_composition_inverse,
      `JainFirst.Unconditional.CompactCompositionInverse.Three, "theorem")]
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
    logInfo m!"COMPACT_COMPOSITION_INVERSE_AXIOMS {row.compress}"
  logInfo m!"COMPACT_COMPOSITION_INVERSE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
