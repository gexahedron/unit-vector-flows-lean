module

public import JainFirst.Unconditional.CompactEndInverse.Vector
import all JainFirst.Unconditional.CompactEndInverse.Vector
public import JainFirst.Unconditional.CompactEndInverse.Response
import all JainFirst.Unconditional.CompactEndInverse.Response
public import JainFirst.Unconditional.CompactEndInverse.Local
import all JainFirst.Unconditional.CompactEndInverse.Local
public import JainFirst.Unconditional.CompactEndInverse.Recovery
import all JainFirst.Unconditional.CompactEndInverse.Recovery
public import JainFirst.Unconditional.CompactEndInverse.Three
import all JainFirst.Unconditional.CompactEndInverse.Three
public import JainFirst.Unconditional.CompactEndInverse.Joint
import all JainFirst.Unconditional.CompactEndInverse.Joint
public import JainFirst.Unconditional.CompactEndInverse.Combine
import all JainFirst.Unconditional.CompactEndInverse.Combine
public import JainFirst.Unconditional.CompactEndInverse.Spectral
import all JainFirst.Unconditional.CompactEndInverse.Spectral
public import JainFirst.Unconditional.CompactEndInverse.EndJets
import all JainFirst.Unconditional.CompactEndInverse.EndJets
public import JainFirst.Unconditional.CompactEndInverse.Centre
import all JainFirst.Unconditional.CompactEndInverse.Centre
public import JainFirst.Unconditional.CompactEndInverse.Neck
import all JainFirst.Unconditional.CompactEndInverse.Neck
public import JainFirst.Unconditional.CompactEndInverse.Small
import all JainFirst.Unconditional.CompactEndInverse.Small
public import JainFirst.Unconditional.CompactEndInverse.Control
import all JainFirst.Unconditional.CompactEndInverse.Control
public import JainFirst.Unconditional.CompactEndInverse.Defect
import all JainFirst.Unconditional.CompactEndInverse.Defect
public import JainFirst.Unconditional.CompactEndInverse.Compare
import all JainFirst.Unconditional.CompactEndInverse.Compare
public import JainFirst.Unconditional.CompactEndInverse.Stationary
import all JainFirst.Unconditional.CompactEndInverse.Stationary
public import JainFirst.Unconditional.CompactEndInverse.Transfer
import all JainFirst.Unconditional.CompactEndInverse.Transfer
public import JainFirst.Unconditional.CompactEndInverse.Insertion
import all JainFirst.Unconditional.CompactEndInverse.Insertion
public import JainFirst.Unconditional.CompactEndInverse.Alignment
import all JainFirst.Unconditional.CompactEndInverse.Alignment
public import JainFirst.Unconditional.CompactEndInverse.Outer
import all JainFirst.Unconditional.CompactEndInverse.Outer
public import JainFirst.Unconditional.CompactEndInverse.Partial
import all JainFirst.Unconditional.CompactEndInverse.Partial
public import JainFirst.Unconditional.CompactEndInverse.Observation
import all JainFirst.Unconditional.CompactEndInverse.Observation
public import JainFirst.Unconditional.CompactEndInverse.Columns
import all JainFirst.Unconditional.CompactEndInverse.Columns
public import JainFirst.Unconditional.CompactEndInverse.Estimate
import all JainFirst.Unconditional.CompactEndInverse.Estimate
public import JainFirst.Unconditional.CompactEndInverse.Adopt
import all JainFirst.Unconditional.CompactEndInverse.Adopt
public import JainFirst.Unconditional.CompactEndInverse.Current
import all JainFirst.Unconditional.CompactEndInverse.Current
public import JainFirst.Unconditional.CompactEndInverse.Measured
import all JainFirst.Unconditional.CompactEndInverse.Measured
public import JainFirst.Unconditional.CompactEndInverse.Member
import all JainFirst.Unconditional.CompactEndInverse.Member
public import JainFirst.Unconditional.CompactEndInverse.Marked
import all JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.CompactEndInverse.Point
import all JainFirst.Unconditional.CompactEndInverse.Point
public import JainFirst.Unconditional.CompactEndInverse.Embedded
import all JainFirst.Unconditional.CompactEndInverse.Embedded
public import JainFirst.Unconditional.CompactEndInverse.TranslationJet
import all JainFirst.Unconditional.CompactEndInverse.TranslationJet
public import JainFirst.Unconditional.CompactEndInverse.Weighted
import all JainFirst.Unconditional.CompactEndInverse.Weighted
public import JainFirst.Unconditional.CompactEndInverse.Decay
import all JainFirst.Unconditional.CompactEndInverse.Decay
public import JainFirst.Unconditional.CompactEndInverse.OrbitImage
import all JainFirst.Unconditional.CompactEndInverse.OrbitImage
public import JainFirst.Unconditional.CompactEndInverse.Onto
import all JainFirst.Unconditional.CompactEndInverse.Onto
public import JainFirst.Unconditional.CompactEndInverse.MatrixBound
import all JainFirst.Unconditional.CompactEndInverse.MatrixBound
public import JainFirst.Unconditional.CompactEndInverse.JetAt
import all JainFirst.Unconditional.CompactEndInverse.JetAt
public import JainFirst.Unconditional.CompactEndInverse.OrbitModel
import all JainFirst.Unconditional.CompactEndInverse.OrbitModel
public import JainFirst.Unconditional.CompactEndInverse.OrbitChart
import all JainFirst.Unconditional.CompactEndInverse.OrbitChart
public import JainFirst.Unconditional.CompactEndInverse.Named
import all JainFirst.Unconditional.CompactEndInverse.Named
public import JainFirst.Unconditional.CompactEndInverse.Common
import all JainFirst.Unconditional.CompactEndInverse.Common
public import JainFirst.Unconditional.CompactEndInverse.Inverse
import all JainFirst.Unconditional.CompactEndInverse.Inverse
public import JainFirst.Unconditional.CompactEndInverse.Rows
import all JainFirst.Unconditional.CompactEndInverse.Rows
public import JainFirst.Unconditional.CompactEndInverse.Paper
import all JainFirst.Unconditional.CompactEndInverse.Paper
import Lean

/-! Audit the sliced derivative of the original compact end-breaking equation, including the parameter increment and the uniform inverse on the three based comparisons. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.ContinuationBreakingSlicedInverse.scaled_test_on_vector
#check @JainFirst.Unconditional.ContinuationBreakingSlicedInverse.negative_test_on_vector
#check @JainFirst.Unconditional.ContinuationBreakingSlicedInverse.positive_test_on_vector
#check @JainFirst.Native.StripAnalysis.compact_vector_response
#check @JainFirst.Native.StripAnalysis.compact_vector_local
#check @JainFirst.Native.StripAnalysis.VectorRecovery
#check @JainFirst.Native.StripAnalysis.compact_vector_recovery
#check @JainFirst.Native.StripAnalysis.compact_end_recoveries
#check @JainFirst.Native.StripAnalysis.compact_end_joint
#check @JainFirst.Native.StripAnalysis.compact_end_patches
#check @JainFirst.Unconditional.CompactCompositionInverse.stationary_direction_at_chord
#check @JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.signed_at_chord
#check @JainFirst.Unconditional.CompactCompositionInverse.end_middle_coordinates
#check @JainFirst.Unconditional.CompactCompositionInverse.end_middle_small
#check @JainFirst.Unconditional.CompactEndInverse.sideOf
#check @JainFirst.Unconditional.CompactEndInverse.shift_eq
#check @JainFirst.Unconditional.CompactEndInverse.shift_center
#check @JainFirst.Unconditional.CompactEndInverse.long
#check @JainFirst.Unconditional.CompactEndInverse.long_eq
#check @JainFirst.Unconditional.CompactEndInverse.memberAt
#check @JainFirst.Unconditional.CompactEndInverse.flow_end
#check @JainFirst.Unconditional.CompactEndInverse.chartAt
#check @JainFirst.Unconditional.CompactEndInverse.coordinatesAt
#check @JainFirst.Unconditional.CompactEndInverse.at_centre
#check @JainFirst.Unconditional.CompactEndInverse.in_coordinates
#check @JainFirst.Unconditional.CompactEndInverse.time_coordinate
#check @JainFirst.Unconditional.CompactEndInverse.middleMap
#check @JainFirst.Unconditional.CompactEndInverse.mid_estimate
#check @JainFirst.Unconditional.CompactEndInverse.late_shift
#check @JainFirst.Unconditional.CompactEndInverse.small_on_neck
#check @JainFirst.Unconditional.CompactEndInverse.control_on_neck
#check @JainFirst.Unconditional.CompactEndInverse.far_exact
#check @JainFirst.Unconditional.CompactEndInverse.neck_defect
#check @JainFirst.Unconditional.CompactEndInverse.compare_neck
#check @JainFirst.Unconditional.CompactEndInverse.stationary_patch
#check @JainFirst.Unconditional.CompactEndInverse.vertical_is_matrix
#check @JainFirst.Unconditional.CompactEndInverse.OrbitLocation
#check @JainFirst.Unconditional.CompactEndInverse.transportVector
#check @JainFirst.Unconditional.CompactEndInverse.transport_smooth
#check @JainFirst.Unconditional.CompactEndInverse.transfer_once
#check @JainFirst.Unconditional.CompactEndInverse.transfer_normalized
#check @JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.StripLocation.compact_orbit_insertion
#check @JainFirst.Unconditional.CompactEndInverse.centralInput
#check @JainFirst.Unconditional.CompactEndInverse.centralOutput
#check @JainFirst.Unconditional.CompactEndInverse.central
#check @JainFirst.Unconditional.CompactEndInverse.original
#check @JainFirst.Unconditional.CompactEndInverse.aligned_at_ends
#check @JainFirst.Unconditional.CompactEndInverse.outer_patch
#check @JainFirst.Unconditional.CompactEndInverse.column
#check @JainFirst.Unconditional.CompactEndInverse.smooth_at_origin
#check @JainFirst.Unconditional.CompactEndInverse.joint_at_centre
#check @JainFirst.Unconditional.CompactEndInverse.Observation
#check @JainFirst.Unconditional.CompactEndInverse.Observation.support
#check @JainFirst.Unconditional.CompactEndInverse.Observation.transfer
#check @JainFirst.Unconditional.CompactEndInverse.MemberLocation
#check @JainFirst.Unconditional.CompactEndInverse.familyColumn
#check @JainFirst.Unconditional.CompactEndInverse.centre_observation
#check @JainFirst.Unconditional.CompactEndInverse.columns
#check @JainFirst.Unconditional.CompactEndInverse.Holds
#check @JainFirst.Unconditional.CompactEndInverse.estimate
#check @JainFirst.Unconditional.CompactEndInverse.adopt
#check @JainFirst.Unconditional.CompactEndInverse.current
#check @JainFirst.Unconditional.CompactEndInverse.MeasuredAt
#check @JainFirst.Unconditional.CompactEndInverse.MemberIndex
#check @JainFirst.Unconditional.CompactEndInverse.OrbitIndex
#check @JainFirst.Unconditional.CompactEndInverse.measured_unique
#check @JainFirst.Unconditional.CompactEndInverse.MemberModel
#check @JainFirst.Unconditional.CompactEndInverse.member_model
#check @JainFirst.Unconditional.CompactEndInverse.brane_eq
#check @JainFirst.Unconditional.CompactEndInverse.FibreRegular
#check @JainFirst.Unconditional.CompactEndInverse.marked_member
#check @JainFirst.Pairwise.compact_local_translation
#check @JainFirst.Pairwise.compact_point_coefficients
#check @JainFirst.Pairwise.compact_translation_jet
#check @JainFirst.Pairwise.compact_weighted_translation
#check @JainFirst.Pairwise.compact_velocity_decay
#check @JainFirst.Pairwise.compact_orbit_frame
#check @JainFirst.Pairwise.compactOrbitImage
#check @JainFirst.Pairwise.compact_orbit_represents
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_orbit_onto
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_feature_bound
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_orbit_jet
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactOrbitModel
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_orbit_from_jet
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_orbit_in_chart
#check @JainFirst.Pairwise.NativeSelectedContinuationRegularity.named_compact_orbit
#check @JainFirst.Unconditional.CompactEndInverse.holds_mono
#check @JainFirst.Unconditional.CompactEndInverse.finite_common_bound
#check @JainFirst.Unconditional.CompactEndInverse.RegularOrbit
#check @JainFirst.Unconditional.CompactEndInverse.compact_end_inverse
#check @JainFirst.Unconditional.CompactEndInverse.paper_regular_fibres
#check @JainFirst.Unconditional.CompactEndInverse.paper_regular_orbits
#check @JainFirst.Unconditional.CompactEndInverse.paper_compact_end_inverse

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactEndInverse.Vector,
    `JainFirst.Unconditional.CompactEndInverse.Response,
    `JainFirst.Unconditional.CompactEndInverse.Local,
    `JainFirst.Unconditional.CompactEndInverse.Recovery,
    `JainFirst.Unconditional.CompactEndInverse.Three,
    `JainFirst.Unconditional.CompactEndInverse.Joint,
    `JainFirst.Unconditional.CompactEndInverse.Combine,
    `JainFirst.Unconditional.CompactEndInverse.Spectral,
    `JainFirst.Unconditional.CompactEndInverse.EndJets,
    `JainFirst.Unconditional.CompactEndInverse.Centre,
    `JainFirst.Unconditional.CompactEndInverse.Neck,
    `JainFirst.Unconditional.CompactEndInverse.Small,
    `JainFirst.Unconditional.CompactEndInverse.Control,
    `JainFirst.Unconditional.CompactEndInverse.Defect,
    `JainFirst.Unconditional.CompactEndInverse.Compare,
    `JainFirst.Unconditional.CompactEndInverse.Stationary,
    `JainFirst.Unconditional.CompactEndInverse.Transfer,
    `JainFirst.Unconditional.CompactEndInverse.Insertion,
    `JainFirst.Unconditional.CompactEndInverse.Alignment,
    `JainFirst.Unconditional.CompactEndInverse.Outer,
    `JainFirst.Unconditional.CompactEndInverse.Partial,
    `JainFirst.Unconditional.CompactEndInverse.Observation,
    `JainFirst.Unconditional.CompactEndInverse.Columns,
    `JainFirst.Unconditional.CompactEndInverse.Estimate,
    `JainFirst.Unconditional.CompactEndInverse.Adopt,
    `JainFirst.Unconditional.CompactEndInverse.Current,
    `JainFirst.Unconditional.CompactEndInverse.Measured,
    `JainFirst.Unconditional.CompactEndInverse.Member,
    `JainFirst.Unconditional.CompactEndInverse.Marked,
    `JainFirst.Unconditional.CompactEndInverse.Point,
    `JainFirst.Unconditional.CompactEndInverse.Embedded,
    `JainFirst.Unconditional.CompactEndInverse.TranslationJet,
    `JainFirst.Unconditional.CompactEndInverse.Weighted,
    `JainFirst.Unconditional.CompactEndInverse.Decay,
    `JainFirst.Unconditional.CompactEndInverse.OrbitImage,
    `JainFirst.Unconditional.CompactEndInverse.Onto,
    `JainFirst.Unconditional.CompactEndInverse.MatrixBound,
    `JainFirst.Unconditional.CompactEndInverse.JetAt,
    `JainFirst.Unconditional.CompactEndInverse.OrbitModel,
    `JainFirst.Unconditional.CompactEndInverse.OrbitChart,
    `JainFirst.Unconditional.CompactEndInverse.Named,
    `JainFirst.Unconditional.CompactEndInverse.Common,
    `JainFirst.Unconditional.CompactEndInverse.Inverse,
    `JainFirst.Unconditional.CompactEndInverse.Rows,
    `JainFirst.Unconditional.CompactEndInverse.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.scaled_test_on_vector,
      `JainFirst.Unconditional.CompactEndInverse.Vector, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.negative_test_on_vector,
      `JainFirst.Unconditional.CompactEndInverse.Vector, "theorem"),
    (`JainFirst.Unconditional.ContinuationBreakingSlicedInverse.positive_test_on_vector,
      `JainFirst.Unconditional.CompactEndInverse.Vector, "theorem"),
    (`JainFirst.Native.StripAnalysis.compact_vector_response,
      `JainFirst.Unconditional.CompactEndInverse.Response, "theorem"),
    (`JainFirst.Native.StripAnalysis.compact_vector_local,
      `JainFirst.Unconditional.CompactEndInverse.Local, "theorem"),
    (`JainFirst.Native.StripAnalysis.VectorRecovery,
      `JainFirst.Unconditional.CompactEndInverse.Recovery, "definition"),
    (`JainFirst.Native.StripAnalysis.compact_vector_recovery,
      `JainFirst.Unconditional.CompactEndInverse.Recovery, "theorem"),
    (`JainFirst.Native.StripAnalysis.compact_end_recoveries,
      `JainFirst.Unconditional.CompactEndInverse.Three, "theorem"),
    (`JainFirst.Native.StripAnalysis.compact_end_joint,
      `JainFirst.Unconditional.CompactEndInverse.Joint, "theorem"),
    (`JainFirst.Native.StripAnalysis.compact_end_patches,
      `JainFirst.Unconditional.CompactEndInverse.Combine, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.stationary_direction_at_chord,
      `JainFirst.Unconditional.CompactEndInverse.Spectral, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.MiddleChart.signed_at_chord,
      `JainFirst.Unconditional.CompactEndInverse.Spectral, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.end_middle_coordinates,
      `JainFirst.Unconditional.CompactEndInverse.EndJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionInverse.end_middle_small,
      `JainFirst.Unconditional.CompactEndInverse.Centre, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.sideOf,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.shift_eq,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.shift_center,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.long,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.long_eq,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.memberAt,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.flow_end,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.chartAt,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.coordinatesAt,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.at_centre,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.in_coordinates,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.time_coordinate,
      `JainFirst.Unconditional.CompactEndInverse.Neck, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.middleMap,
      `JainFirst.Unconditional.CompactEndInverse.Small, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.mid_estimate,
      `JainFirst.Unconditional.CompactEndInverse.Small, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.late_shift,
      `JainFirst.Unconditional.CompactEndInverse.Small, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.small_on_neck,
      `JainFirst.Unconditional.CompactEndInverse.Small, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.control_on_neck,
      `JainFirst.Unconditional.CompactEndInverse.Control, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.far_exact,
      `JainFirst.Unconditional.CompactEndInverse.Defect, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.neck_defect,
      `JainFirst.Unconditional.CompactEndInverse.Defect, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.compare_neck,
      `JainFirst.Unconditional.CompactEndInverse.Compare, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.stationary_patch,
      `JainFirst.Unconditional.CompactEndInverse.Stationary, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.vertical_is_matrix,
      `JainFirst.Unconditional.CompactEndInverse.Transfer, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.OrbitLocation,
      `JainFirst.Unconditional.CompactEndInverse.Transfer, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.transportVector,
      `JainFirst.Unconditional.CompactEndInverse.Transfer, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.transport_smooth,
      `JainFirst.Unconditional.CompactEndInverse.Transfer, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.transfer_once,
      `JainFirst.Unconditional.CompactEndInverse.Transfer, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.transfer_normalized,
      `JainFirst.Unconditional.CompactEndInverse.Transfer, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.StripLocation.compact_orbit_insertion,
      `JainFirst.Unconditional.CompactEndInverse.Insertion, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.centralInput,
      `JainFirst.Unconditional.CompactEndInverse.Alignment, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.centralOutput,
      `JainFirst.Unconditional.CompactEndInverse.Alignment, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.central,
      `JainFirst.Unconditional.CompactEndInverse.Alignment, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.original,
      `JainFirst.Unconditional.CompactEndInverse.Alignment, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.aligned_at_ends,
      `JainFirst.Unconditional.CompactEndInverse.Alignment, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.outer_patch,
      `JainFirst.Unconditional.CompactEndInverse.Outer, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.column,
      `JainFirst.Unconditional.CompactEndInverse.Partial, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.smooth_at_origin,
      `JainFirst.Unconditional.CompactEndInverse.Partial, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.joint_at_centre,
      `JainFirst.Unconditional.CompactEndInverse.Partial, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.Observation,
      `JainFirst.Unconditional.CompactEndInverse.Observation, "inductive"),
    (`JainFirst.Unconditional.CompactEndInverse.Observation.support,
      `JainFirst.Unconditional.CompactEndInverse.Observation, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.Observation.transfer,
      `JainFirst.Unconditional.CompactEndInverse.Observation, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.MemberLocation,
      `JainFirst.Unconditional.CompactEndInverse.Columns, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.familyColumn,
      `JainFirst.Unconditional.CompactEndInverse.Columns, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.centre_observation,
      `JainFirst.Unconditional.CompactEndInverse.Columns, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.columns,
      `JainFirst.Unconditional.CompactEndInverse.Columns, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.Holds,
      `JainFirst.Unconditional.CompactEndInverse.Estimate, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.estimate,
      `JainFirst.Unconditional.CompactEndInverse.Estimate, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.adopt,
      `JainFirst.Unconditional.CompactEndInverse.Adopt, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.current,
      `JainFirst.Unconditional.CompactEndInverse.Current, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.MeasuredAt,
      `JainFirst.Unconditional.CompactEndInverse.Measured, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.MemberIndex,
      `JainFirst.Unconditional.CompactEndInverse.Measured, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.OrbitIndex,
      `JainFirst.Unconditional.CompactEndInverse.Measured, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.measured_unique,
      `JainFirst.Unconditional.CompactEndInverse.Measured, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.MemberModel,
      `JainFirst.Unconditional.CompactEndInverse.Member, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.member_model,
      `JainFirst.Unconditional.CompactEndInverse.Member, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.brane_eq,
      `JainFirst.Unconditional.CompactEndInverse.Marked, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.FibreRegular,
      `JainFirst.Unconditional.CompactEndInverse.Marked, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.marked_member,
      `JainFirst.Unconditional.CompactEndInverse.Marked, "theorem"),
    (`JainFirst.Pairwise.compact_local_translation,
      `JainFirst.Unconditional.CompactEndInverse.Point, "theorem"),
    (`JainFirst.Pairwise.compact_point_coefficients,
      `JainFirst.Unconditional.CompactEndInverse.Embedded, "theorem"),
    (`JainFirst.Pairwise.compact_translation_jet,
      `JainFirst.Unconditional.CompactEndInverse.TranslationJet, "theorem"),
    (`JainFirst.Pairwise.compact_weighted_translation,
      `JainFirst.Unconditional.CompactEndInverse.Weighted, "theorem"),
    (`JainFirst.Pairwise.compact_velocity_decay,
      `JainFirst.Unconditional.CompactEndInverse.Decay, "theorem"),
    (`JainFirst.Pairwise.compact_orbit_frame,
      `JainFirst.Unconditional.CompactEndInverse.OrbitImage, "theorem"),
    (`JainFirst.Pairwise.compactOrbitImage,
      `JainFirst.Unconditional.CompactEndInverse.OrbitImage, "definition"),
    (`JainFirst.Pairwise.compact_orbit_represents,
      `JainFirst.Unconditional.CompactEndInverse.OrbitImage, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_orbit_onto,
      `JainFirst.Unconditional.CompactEndInverse.Onto, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_feature_bound,
      `JainFirst.Unconditional.CompactEndInverse.MatrixBound, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_orbit_jet,
      `JainFirst.Unconditional.CompactEndInverse.JetAt, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.CompactOrbitModel,
      `JainFirst.Unconditional.CompactEndInverse.OrbitModel, "definition"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_orbit_from_jet,
      `JainFirst.Unconditional.CompactEndInverse.OrbitModel, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.compact_orbit_in_chart,
      `JainFirst.Unconditional.CompactEndInverse.OrbitChart, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationRegularity.named_compact_orbit,
      `JainFirst.Unconditional.CompactEndInverse.Named, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.holds_mono,
      `JainFirst.Unconditional.CompactEndInverse.Common, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.finite_common_bound,
      `JainFirst.Unconditional.CompactEndInverse.Common, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.RegularOrbit,
      `JainFirst.Unconditional.CompactEndInverse.Inverse, "definition"),
    (`JainFirst.Unconditional.CompactEndInverse.compact_end_inverse,
      `JainFirst.Unconditional.CompactEndInverse.Inverse, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.paper_regular_fibres,
      `JainFirst.Unconditional.CompactEndInverse.Rows, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.paper_regular_orbits,
      `JainFirst.Unconditional.CompactEndInverse.Rows, "theorem"),
    (`JainFirst.Unconditional.CompactEndInverse.paper_compact_end_inverse,
      `JainFirst.Unconditional.CompactEndInverse.Paper, "theorem")]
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
    logInfo m!"COMPACT_END_INVERSE_AXIOMS {row.compress}"
  logInfo m!"COMPACT_END_INVERSE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
