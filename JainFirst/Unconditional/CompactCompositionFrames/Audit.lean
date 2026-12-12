module

public import JainFirst.Unconditional.CompactCompositionFrames.Clock
import all JainFirst.Unconditional.CompactCompositionFrames.Clock
public import JainFirst.Unconditional.CompactCompositionFrames.Agreement
import all JainFirst.Unconditional.CompactCompositionFrames.Agreement
public import JainFirst.Unconditional.CompactCompositionFrames.Perturbation
import all JainFirst.Unconditional.CompactCompositionFrames.Perturbation
public import JainFirst.Unconditional.CompactCompositionFrames.ClockJets
import all JainFirst.Unconditional.CompactCompositionFrames.ClockJets
public import JainFirst.Unconditional.CompactCompositionFrames.Readout
import all JainFirst.Unconditional.CompactCompositionFrames.Readout
public import JainFirst.Unconditional.CompactCompositionFrames.Sections
import all JainFirst.Unconditional.CompactCompositionFrames.Sections
public import JainFirst.Unconditional.CompactCompositionFrames.Straighten
import all JainFirst.Unconditional.CompactCompositionFrames.Straighten
public import JainFirst.Unconditional.CompactCompositionFrames.Flow
import all JainFirst.Unconditional.CompactCompositionFrames.Flow
public import JainFirst.Unconditional.CompactCompositionFrames.FlowJets
import all JainFirst.Unconditional.CompactCompositionFrames.FlowJets
public import JainFirst.Unconditional.CompactCompositionFrames.Tangent
import all JainFirst.Unconditional.CompactCompositionFrames.Tangent
public import JainFirst.Unconditional.CompactCompositionFrames.Matrix
import all JainFirst.Unconditional.CompactCompositionFrames.Matrix
public import JainFirst.Unconditional.CompactCompositionFrames.MatrixJets
import all JainFirst.Unconditional.CompactCompositionFrames.MatrixJets
public import JainFirst.Unconditional.CompactCompositionFrames.Transports
import all JainFirst.Unconditional.CompactCompositionFrames.Transports
public import JainFirst.Unconditional.CompactCompositionFrames.Retained
import all JainFirst.Unconditional.CompactCompositionFrames.Retained
public import JainFirst.Unconditional.CompactCompositionFrames.Pieces
import all JainFirst.Unconditional.CompactCompositionFrames.Pieces
public import JainFirst.Unconditional.CompactCompositionFrames.Trace
import all JainFirst.Unconditional.CompactCompositionFrames.Trace
public import JainFirst.Unconditional.CompactCompositionFrames.Family
import all JainFirst.Unconditional.CompactCompositionFrames.Family
public import JainFirst.Unconditional.CompactCompositionFrames.Construct
import all JainFirst.Unconditional.CompactCompositionFrames.Construct
public import JainFirst.Unconditional.CompactCompositionFrames.Selected
import all JainFirst.Unconditional.CompactCompositionFrames.Selected
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds
import all JainFirst.Unconditional.CompactCompositionFrames.Bounds
public import JainFirst.Unconditional.CompactCompositionFrames.ImageEnd
import all JainFirst.Unconditional.CompactCompositionFrames.ImageEnd
public import JainFirst.Unconditional.CompactCompositionFrames.Outgoing
import all JainFirst.Unconditional.CompactCompositionFrames.Outgoing
public import JainFirst.Unconditional.CompactCompositionFrames.Three
import all JainFirst.Unconditional.CompactCompositionFrames.Three
import Lean

/-! Audit the restored equations on the three selected compact composition families, including the transported outgoing middle datum. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactCompositionFrames.clip_bounds
#check @JainFirst.Unconditional.CompactCompositionFrames.clip_left
#check @JainFirst.Unconditional.CompactCompositionFrames.clip_right
#check @JainFirst.Unconditional.CompactCompositionFrames.coefficientLength
#check @JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_left
#check @JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_right
#check @JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_middle
#check @JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_range
#check @JainFirst.Unconditional.CompactCompositionFrames.clip_agrees
#check @JainFirst.Unconditional.CompactCompositionFrames.fixed_length_base
#check @JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_core
#check @JainFirst.Unconditional.CompactCompositionFrames.perturbation_agrees
#check @JainFirst.Unconditional.CompactCompositionFrames.clockParameter
#check @JainFirst.Unconditional.CompactCompositionFrames.equation
#check @JainFirst.Unconditional.CompactCompositionFrames.exact_coefficients
#check @JainFirst.Unconditional.CompactCompositionFrames.clocks
#check @JainFirst.Unconditional.CompactCompositionFrames.clocks_smooth
#check @JainFirst.Unconditional.CompactCompositionFrames.clip_differential
#check @JainFirst.Unconditional.CompactCompositionFrames.clocks_bound
#check @JainFirst.Unconditional.CompactCompositionFrames.stripParameter_dense
#check @JainFirst.Unconditional.CompactCompositionFrames.clocks_compactified
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.exact_window_readout
#check @JainFirst.Unconditional.CompactCompositionFrames.uniform_compact_sections
#check @JainFirst.Unconditional.CompactCompositionFrames.straightened_smooth
#check @JainFirst.Unconditional.CompactCompositionFrames.straightened_jet
#check @JainFirst.Unconditional.CompactCompositionFrames.straightened_cut
#check @JainFirst.Unconditional.CompactCompositionFrames.extend_flow
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow
#check @JainFirst.Unconditional.CompactCompositionFrames.ambientFlow_exists
#check @JainFirst.Unconditional.CompactCompositionFrames.exists_lift_bound
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.exists_straight_bound
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.exists_unstraight_bound
#check @JainFirst.Unconditional.CompactCompositionFrames.chordMap
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.vertical
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.vertical_smooth
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.vertical_incl
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.push
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.push_smooth
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.push_actual
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.features
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.compact_features
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.features_actual
#check @JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.features_bound
#check @JainFirst.Unconditional.CompactCompositionFrames.rotPos_smooth
#check @JainFirst.Unconditional.CompactCompositionFrames.physicalMatrix
#check @JainFirst.Unconditional.CompactCompositionFrames.physicalMatrix_smooth
#check @JainFirst.Unconditional.CompactCompositionFrames.matrixField
#check @JainFirst.Unconditional.CompactCompositionFrames.matrix_features
#check @JainFirst.Unconditional.CompactCompositionFrames.ambient_of_features
#check @JainFirst.Unconditional.CompactCompositionFrames.matrixField_jet
#check @JainFirst.Unconditional.CompactCompositionFrames.raw_transports
#check @JainFirst.Unconditional.CompactCompositionFrames.Transports
#check @JainFirst.Unconditional.CompactCompositionFrames.Follows
#check @JainFirst.Unconditional.CompactCompositionFrames.retained_frames
#check @JainFirst.Unconditional.CompactCompositionFrames.compact_piece_bound
#check @JainFirst.Unconditional.CompactCompositionFrames.trace_compacts
#check @JainFirst.Unconditional.CompactCompositionFrames.Restored
#check @JainFirst.Unconditional.CompactCompositionFrames.AtLength
#check @JainFirst.Unconditional.CompactCompositionFrames.Family
#check @JainFirst.Unconditional.CompactCompositionFrames.nonempty_family_of_embeddings
#check @JainFirst.Unconditional.CompactCompositionFrames.recovered_brane
#check @JainFirst.Unconditional.CompactCompositionFrames.nonempty_family
#check @JainFirst.Unconditional.CompactCompositionFrames.Family.equation
#check @JainFirst.Unconditional.CompactCompositionFrames.Family.radius
#check @JainFirst.Unconditional.CompactCompositionFrames.Family.smooth
#check @JainFirst.Unconditional.CompactCompositionFrames.Family.physical
#check @JainFirst.Unconditional.CompactCompositionFrames.Family.jet
#check @JainFirst.Unconditional.CompactCompositionFrames.Family.small
#check @JainFirst.Unconditional.CompactCompositionFrames.Family.bound
#check @JainFirst.Unconditional.CompactCompositionFrames.Family.common_at
#check @JainFirst.Unconditional.CompactCompositionFrames.Selected
#check @JainFirst.Unconditional.CompactCompositionFrames.selected_exists
#check @JainFirst.Unconditional.CompactCompositionFrames.Selected.common
#check @JainFirst.Unconditional.CompactCompositionFrames.Selected.uniform_small
#check @JainFirst.Unconditional.CompactCompositionFrames.Selected.rigid_bounds
#check @JainFirst.Unconditional.CompactCompositionFrames.image_nondegenerate
#check @JainFirst.Unconditional.CompactCompositionFrames.imageDatum
#check @JainFirst.Unconditional.CompactCompositionFrames.upper_embedding
#check @JainFirst.Unconditional.CompactCompositionFrames.outgoing_transverse
#check @JainFirst.Unconditional.CompactCompositionFrames.outgoing_end
#check @JainFirst.Unconditional.CompactCompositionFrames.present_upper
#check @JainFirst.Unconditional.CompactCompositionFrames.based_trips
#check @JainFirst.Unconditional.CompactCompositionFrames.selected_compact_composition_frames

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactCompositionFrames.Clock,
    `JainFirst.Unconditional.CompactCompositionFrames.Agreement,
    `JainFirst.Unconditional.CompactCompositionFrames.Perturbation,
    `JainFirst.Unconditional.CompactCompositionFrames.ClockJets,
    `JainFirst.Unconditional.CompactCompositionFrames.Readout,
    `JainFirst.Unconditional.CompactCompositionFrames.Sections,
    `JainFirst.Unconditional.CompactCompositionFrames.Straighten,
    `JainFirst.Unconditional.CompactCompositionFrames.Flow,
    `JainFirst.Unconditional.CompactCompositionFrames.FlowJets,
    `JainFirst.Unconditional.CompactCompositionFrames.Tangent,
    `JainFirst.Unconditional.CompactCompositionFrames.Matrix,
    `JainFirst.Unconditional.CompactCompositionFrames.MatrixJets,
    `JainFirst.Unconditional.CompactCompositionFrames.Transports,
    `JainFirst.Unconditional.CompactCompositionFrames.Retained,
    `JainFirst.Unconditional.CompactCompositionFrames.Pieces,
    `JainFirst.Unconditional.CompactCompositionFrames.Trace,
    `JainFirst.Unconditional.CompactCompositionFrames.Family,
    `JainFirst.Unconditional.CompactCompositionFrames.Construct,
    `JainFirst.Unconditional.CompactCompositionFrames.Selected,
    `JainFirst.Unconditional.CompactCompositionFrames.Bounds,
    `JainFirst.Unconditional.CompactCompositionFrames.ImageEnd,
    `JainFirst.Unconditional.CompactCompositionFrames.Outgoing,
    `JainFirst.Unconditional.CompactCompositionFrames.Three]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactCompositionFrames.clip_bounds,
      `JainFirst.Unconditional.CompactCompositionFrames.Clock, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.clip_left,
      `JainFirst.Unconditional.CompactCompositionFrames.Clock, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.clip_right,
      `JainFirst.Unconditional.CompactCompositionFrames.Clock, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.coefficientLength,
      `JainFirst.Unconditional.CompactCompositionFrames.Clock, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_left,
      `JainFirst.Unconditional.CompactCompositionFrames.Clock, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_right,
      `JainFirst.Unconditional.CompactCompositionFrames.Clock, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_middle,
      `JainFirst.Unconditional.CompactCompositionFrames.Clock, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_range,
      `JainFirst.Unconditional.CompactCompositionFrames.Clock, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.clip_agrees,
      `JainFirst.Unconditional.CompactCompositionFrames.Agreement, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.fixed_length_base,
      `JainFirst.Unconditional.CompactCompositionFrames.Agreement, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.coefficientLength_core,
      `JainFirst.Unconditional.CompactCompositionFrames.Perturbation, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.perturbation_agrees,
      `JainFirst.Unconditional.CompactCompositionFrames.Perturbation, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.clockParameter,
      `JainFirst.Unconditional.CompactCompositionFrames.Perturbation, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.equation,
      `JainFirst.Unconditional.CompactCompositionFrames.Perturbation, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.exact_coefficients,
      `JainFirst.Unconditional.CompactCompositionFrames.Perturbation, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.clocks,
      `JainFirst.Unconditional.CompactCompositionFrames.ClockJets, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.clocks_smooth,
      `JainFirst.Unconditional.CompactCompositionFrames.ClockJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.clip_differential,
      `JainFirst.Unconditional.CompactCompositionFrames.ClockJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.clocks_bound,
      `JainFirst.Unconditional.CompactCompositionFrames.ClockJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.stripParameter_dense,
      `JainFirst.Unconditional.CompactCompositionFrames.ClockJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.clocks_compactified,
      `JainFirst.Unconditional.CompactCompositionFrames.ClockJets, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients.exact_window_readout,
      `JainFirst.Unconditional.CompactCompositionFrames.Readout, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.uniform_compact_sections,
      `JainFirst.Unconditional.CompactCompositionFrames.Sections, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.straightened_smooth,
      `JainFirst.Unconditional.CompactCompositionFrames.Straighten, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.straightened_jet,
      `JainFirst.Unconditional.CompactCompositionFrames.Straighten, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.straightened_cut,
      `JainFirst.Unconditional.CompactCompositionFrames.Straighten, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.extend_flow,
      `JainFirst.Unconditional.CompactCompositionFrames.Flow, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow,
      `JainFirst.Unconditional.CompactCompositionFrames.Flow, "inductive"),
    (`JainFirst.Unconditional.CompactCompositionFrames.ambientFlow_exists,
      `JainFirst.Unconditional.CompactCompositionFrames.Flow, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.exists_lift_bound,
      `JainFirst.Unconditional.CompactCompositionFrames.FlowJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.exists_straight_bound,
      `JainFirst.Unconditional.CompactCompositionFrames.FlowJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.exists_unstraight_bound,
      `JainFirst.Unconditional.CompactCompositionFrames.FlowJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.chordMap,
      `JainFirst.Unconditional.CompactCompositionFrames.Tangent, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.vertical,
      `JainFirst.Unconditional.CompactCompositionFrames.Tangent, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.vertical_smooth,
      `JainFirst.Unconditional.CompactCompositionFrames.Tangent, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.vertical_incl,
      `JainFirst.Unconditional.CompactCompositionFrames.Tangent, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.push,
      `JainFirst.Unconditional.CompactCompositionFrames.Tangent, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.push_smooth,
      `JainFirst.Unconditional.CompactCompositionFrames.Tangent, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.push_actual,
      `JainFirst.Unconditional.CompactCompositionFrames.Tangent, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.features,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.compact_features,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.features_actual,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AmbientFlow.features_bound,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.rotPos_smooth,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.physicalMatrix,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.physicalMatrix_smooth,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.matrixField,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.matrix_features,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.ambient_of_features,
      `JainFirst.Unconditional.CompactCompositionFrames.Matrix, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.matrixField_jet,
      `JainFirst.Unconditional.CompactCompositionFrames.MatrixJets, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.raw_transports,
      `JainFirst.Unconditional.CompactCompositionFrames.Transports, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Transports,
      `JainFirst.Unconditional.CompactCompositionFrames.Retained, "inductive"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Follows,
      `JainFirst.Unconditional.CompactCompositionFrames.Retained, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.retained_frames,
      `JainFirst.Unconditional.CompactCompositionFrames.Retained, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.compact_piece_bound,
      `JainFirst.Unconditional.CompactCompositionFrames.Pieces, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.trace_compacts,
      `JainFirst.Unconditional.CompactCompositionFrames.Trace, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Restored,
      `JainFirst.Unconditional.CompactCompositionFrames.Family, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.AtLength,
      `JainFirst.Unconditional.CompactCompositionFrames.Family, "inductive"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Family,
      `JainFirst.Unconditional.CompactCompositionFrames.Family, "inductive"),
    (`JainFirst.Unconditional.CompactCompositionFrames.nonempty_family_of_embeddings,
      `JainFirst.Unconditional.CompactCompositionFrames.Construct, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.recovered_brane,
      `JainFirst.Unconditional.CompactCompositionFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.nonempty_family,
      `JainFirst.Unconditional.CompactCompositionFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Family.equation,
      `JainFirst.Unconditional.CompactCompositionFrames.Selected, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Family.radius,
      `JainFirst.Unconditional.CompactCompositionFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Family.smooth,
      `JainFirst.Unconditional.CompactCompositionFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Family.physical,
      `JainFirst.Unconditional.CompactCompositionFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Family.jet,
      `JainFirst.Unconditional.CompactCompositionFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Family.small,
      `JainFirst.Unconditional.CompactCompositionFrames.Selected, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Family.bound,
      `JainFirst.Unconditional.CompactCompositionFrames.Bounds, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Family.common_at,
      `JainFirst.Unconditional.CompactCompositionFrames.Bounds, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Selected,
      `JainFirst.Unconditional.CompactCompositionFrames.Bounds, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.selected_exists,
      `JainFirst.Unconditional.CompactCompositionFrames.Bounds, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Selected.common,
      `JainFirst.Unconditional.CompactCompositionFrames.Bounds, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Selected.uniform_small,
      `JainFirst.Unconditional.CompactCompositionFrames.Bounds, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.Selected.rigid_bounds,
      `JainFirst.Unconditional.CompactCompositionFrames.Bounds, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.image_nondegenerate,
      `JainFirst.Unconditional.CompactCompositionFrames.ImageEnd, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.imageDatum,
      `JainFirst.Unconditional.CompactCompositionFrames.Outgoing, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.upper_embedding,
      `JainFirst.Unconditional.CompactCompositionFrames.Outgoing, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.outgoing_transverse,
      `JainFirst.Unconditional.CompactCompositionFrames.Outgoing, "theorem"),
    (`JainFirst.Unconditional.CompactCompositionFrames.outgoing_end,
      `JainFirst.Unconditional.CompactCompositionFrames.Outgoing, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.present_upper,
      `JainFirst.Unconditional.CompactCompositionFrames.Three, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.based_trips,
      `JainFirst.Unconditional.CompactCompositionFrames.Three, "definition"),
    (`JainFirst.Unconditional.CompactCompositionFrames.selected_compact_composition_frames,
      `JainFirst.Unconditional.CompactCompositionFrames.Three, "theorem")]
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
    logInfo m!"COMPACT_COMPOSITION_FRAMES_AXIOMS {row.compress}"
  logInfo m!"COMPACT_COMPOSITION_FRAMES_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
