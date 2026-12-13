module

public import JainFirst.Unconditional.CompactChainMaps.Wind
import all JainFirst.Unconditional.CompactChainMaps.Wind
public import JainFirst.Unconditional.CompactChainMaps.Sides
import all JainFirst.Unconditional.CompactChainMaps.Sides
public import JainFirst.Unconditional.CompactChainMaps.Closed
import all JainFirst.Unconditional.CompactChainMaps.Closed
public import JainFirst.Unconditional.CompactChainMaps.Control
import all JainFirst.Unconditional.CompactChainMaps.Control
public import JainFirst.Unconditional.CompactChainMaps.Residual
import all JainFirst.Unconditional.CompactChainMaps.Residual
public import JainFirst.Unconditional.CompactChainMaps.Norm
import all JainFirst.Unconditional.CompactChainMaps.Norm
public import JainFirst.Unconditional.CompactChainMaps.Upper
import all JainFirst.Unconditional.CompactChainMaps.Upper
public import JainFirst.Unconditional.CompactChainMaps.Energy
import all JainFirst.Unconditional.CompactChainMaps.Energy
public import JainFirst.Unconditional.CompactChainMaps.Face
import all JainFirst.Unconditional.CompactChainMaps.Face
public import JainFirst.Unconditional.CompactChainMaps.Image
import all JainFirst.Unconditional.CompactChainMaps.Image
public import JainFirst.Unconditional.CompactChainMaps.Measure
import all JainFirst.Unconditional.CompactChainMaps.Measure
public import JainFirst.Unconditional.CompactChainMaps.Autonomous
import all JainFirst.Unconditional.CompactChainMaps.Autonomous
public import JainFirst.Unconditional.CompactChainMaps.State
import all JainFirst.Unconditional.CompactChainMaps.State
public import JainFirst.Unconditional.CompactChainMaps.Tails
import all JainFirst.Unconditional.CompactChainMaps.Tails
public import JainFirst.Unconditional.CompactChainMaps.Levels
import all JainFirst.Unconditional.CompactChainMaps.Levels
public import JainFirst.Unconditional.CompactChainMaps.Extraction
import all JainFirst.Unconditional.CompactChainMaps.Extraction
public import JainFirst.Unconditional.CompactChainMaps.Matched
import all JainFirst.Unconditional.CompactChainMaps.Matched
public import JainFirst.Unconditional.CompactChainMaps.Limit
import all JainFirst.Unconditional.CompactChainMaps.Limit
public import JainFirst.Unconditional.CompactChainMaps.Finite
import all JainFirst.Unconditional.CompactChainMaps.Finite
public import JainFirst.Unconditional.CompactChainMaps.Visits
import all JainFirst.Unconditional.CompactChainMaps.Visits
public import JainFirst.Unconditional.CompactChainMaps.Alternatives
import all JainFirst.Unconditional.CompactChainMaps.Alternatives
public import JainFirst.Unconditional.CompactChainMaps.Fibre
import all JainFirst.Unconditional.CompactChainMaps.Fibre
public import JainFirst.Unconditional.CompactChainMaps.Weight
import all JainFirst.Unconditional.CompactChainMaps.Weight
public import JainFirst.Unconditional.CompactChainMaps.Shape
import all JainFirst.Unconditional.CompactChainMaps.Shape
public import JainFirst.Unconditional.CompactChainMaps.Cut
import all JainFirst.Unconditional.CompactChainMaps.Cut
public import JainFirst.Unconditional.CompactChainMaps.Recenter
import all JainFirst.Unconditional.CompactChainMaps.Recenter
public import JainFirst.Unconditional.CompactChainMaps.Sew
import all JainFirst.Unconditional.CompactChainMaps.Sew
public import JainFirst.Unconditional.CompactChainMaps.Pair
import all JainFirst.Unconditional.CompactChainMaps.Pair
public import JainFirst.Unconditional.CompactChainMaps.Product
import all JainFirst.Unconditional.CompactChainMaps.Product
public import JainFirst.Unconditional.CompactChainMaps.Supply
import all JainFirst.Unconditional.CompactChainMaps.Supply
public import JainFirst.Unconditional.CompactChainMaps.Character
import all JainFirst.Unconditional.CompactChainMaps.Character
public import JainFirst.Unconditional.CompactChainMaps.Matrix
import all JainFirst.Unconditional.CompactChainMaps.Matrix
public import JainFirst.Unconditional.CompactChainMaps.Readback
import all JainFirst.Unconditional.CompactChainMaps.Readback
public import JainFirst.Unconditional.CompactChainMaps.CollarEnergy
import all JainFirst.Unconditional.CompactChainMaps.CollarEnergy
public import JainFirst.Unconditional.CompactChainMaps.Bridge
import all JainFirst.Unconditional.CompactChainMaps.Bridge
public import JainFirst.Unconditional.CompactChainMaps.Growing
import all JainFirst.Unconditional.CompactChainMaps.Growing
public import JainFirst.Unconditional.CompactChainMaps.RigidInverse
import all JainFirst.Unconditional.CompactChainMaps.RigidInverse
public import JainFirst.Unconditional.CompactChainMaps.SelectedRay
import all JainFirst.Unconditional.CompactChainMaps.SelectedRay
public import JainFirst.Unconditional.CompactChainMaps.Counts
import all JainFirst.Unconditional.CompactChainMaps.Counts
public import JainFirst.Unconditional.CompactChainMaps.ImageFinite
import all JainFirst.Unconditional.CompactChainMaps.ImageFinite
public import JainFirst.Unconditional.CompactChainMaps.Endpoints
import all JainFirst.Unconditional.CompactChainMaps.Endpoints
public import JainFirst.Unconditional.CompactChainMaps.Pairs
import all JainFirst.Unconditional.CompactChainMaps.Pairs
public import JainFirst.Unconditional.CompactChainMaps.Labels
import all JainFirst.Unconditional.CompactChainMaps.Labels
public import JainFirst.Unconditional.CompactChainMaps.Primary
import all JainFirst.Unconditional.CompactChainMaps.Primary
public import JainFirst.Unconditional.CompactChainMaps.Paper
import all JainFirst.Unconditional.CompactChainMaps.Paper
import Lean

/-! Verify the finite weighted identities on all six original compact members. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.FixedContinuationEnergy.EvenWinding
#check @JainFirst.Unconditional.FixedContinuationEnergy.EvenOn
#check @JainFirst.Unconditional.FixedContinuationEnergy.winding_of_support
#check @JainFirst.Unconditional.FixedContinuationEnergy.flow_even_winding
#check @JainFirst.Unconditional.FixedContinuationEnergy.vertex_even
#check @JainFirst.Unconditional.FixedContinuationEnergy.stage_even
#check @JainFirst.Unconditional.FixedContinuationEnergy.trace_even
#check @JainFirst.Unconditional.FixedContinuationEnergy.compact_even
#check @JainFirst.Unconditional.CompactChainMaps.flow_derivative_control
#check @JainFirst.Floer.V4.UpperTransport.pushTangent
#check @JainFirst.Floer.V4.UpperTransport.pushTangent_apply
#check @JainFirst.Floer.V4.UpperTransport.pushTangent_symm
#check @JainFirst.Floer.V4.UpperTransport.residual_forward
#check @JainFirst.Unconditional.CompactChainMaps.push_control
#check @JainFirst.Unconditional.CompactChainMaps.upper_regular
#check @JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit.compact_one_energy
#check @JainFirst.Unconditional.CompactChainMaps.end_jets
#check @JainFirst.Unconditional.CompactChainMaps.EndRegular
#check @JainFirst.Unconditional.CompactChainMaps.regular_identity
#check @JainFirst.Unconditional.CompactChainMaps.swap
#check @JainFirst.Unconditional.CompactChainMaps.supplied_swap
#check @JainFirst.Unconditional.CompactChainMaps.image_regular
#check @JainFirst.Unconditional.CompactChainMaps.regular_measure
#check @JainFirst.Unconditional.CompactChainMaps.Mark
#check @JainFirst.Unconditional.CompactChainMaps.autonomous_index
#check @JainFirst.Unconditional.CompactChainMaps.mark_iff_isolated
#check @JainFirst.Unconditional.CompactChainMaps.Indexed
#check @JainFirst.Unconditional.CompactChainMaps.index_reading
#check @JainFirst.Unconditional.CompactChainMaps.member_bound
#check @JainFirst.Unconditional.CompactChainMaps.OpenOrbit
#check @JainFirst.Unconditional.CompactChainMaps.EndReadings
#check @JainFirst.Unconditional.CompactChainMaps.readings
#check @JainFirst.Unconditional.CompactChainMaps.orbit_reading
#check @JainFirst.Unconditional.CompactChainMaps.read_levels
#check @JainFirst.Unconditional.CompactChainMaps.Transverse
#check @JainFirst.Unconditional.CompactChainMaps.FrameData
#check @JainFirst.Unconditional.CompactChainMaps.frame_data
#check @JainFirst.Unconditional.CompactChainMaps.compact_carrier
#check @JainFirst.Unconditional.CompactChainMaps.complete_end
#check @JainFirst.Unconditional.CompactChainMaps.complete_member
#check @JainFirst.Unconditional.CompactChainMaps.matched
#check @JainFirst.Unconditional.CompactChainMaps.central_limit
#check @JainFirst.Unconditional.CompactChainMaps.finite_member
#check @JainFirst.Unconditional.CompactChainMaps.Rigid
#check @JainFirst.Unconditional.CompactChainMaps.Trace
#check @JainFirst.Unconditional.CompactChainMaps.Visits
#check @JainFirst.Unconditional.CompactChainMaps.read_split
#check @JainFirst.Unconditional.CompactChainMaps.intact
#check @JainFirst.Unconditional.CompactChainMaps.compact_alternatives
#check @JainFirst.Unconditional.CompactChainMaps.fixed_point
#check @JainFirst.Unconditional.CompactChainMaps.fixed_locus
#check @JainFirst.Unconditional.CompactChainMaps.fixed_real
#check @JainFirst.Unconditional.CompactChainMaps.fixed_countable
#check @JainFirst.Unconditional.CompactChainMaps.fixed_weight
#check @JainFirst.Unconditional.CompactChainMaps.has_rep
#check @JainFirst.Unconditional.CompactChainMaps.rep
#check @JainFirst.Unconditional.CompactChainMaps.rep_eq
#check @JainFirst.Unconditional.CompactChainMaps.rep_open
#check @JainFirst.Unconditional.CompactChainMaps.rep_related
#check @JainFirst.Unconditional.CompactChainMaps.shape
#check @JainFirst.Unconditional.CompactChainMaps.same_end
#check @JainFirst.Unconditional.CompactChainMaps.Sees
#check @JainFirst.Unconditional.CompactChainMaps.fixed_cases
#check @JainFirst.Unconditional.CompactChainMaps.TailAt
#check @JainFirst.Unconditional.CompactChainMaps.fixed_cut
#check @JainFirst.Unconditional.CompactChainMaps.trace_rep
#check @JainFirst.Unconditional.CompactChainMaps.hits
#check @JainFirst.Unconditional.CompactChainMaps.good
#check @JainFirst.Unconditional.CompactChainMaps.sewn_class
#check @JainFirst.Unconditional.CompactChainMaps.index_sum
#check @JainFirst.Unconditional.CompactChainMaps.member_rep
#check @JainFirst.Unconditional.CompactChainMaps.orbit_rep
#check @JainFirst.Unconditional.CompactChainMaps.output_product
#check @JainFirst.Unconditional.CompactChainMaps.input_product
#check @JainFirst.Unconditional.CompactChainMaps.ReadOrbit
#check @JainFirst.Unconditional.CompactChainMaps.Rays
#check @JainFirst.Unconditional.CompactChainMaps.output_tail
#check @JainFirst.Unconditional.CompactChainMaps.input_tail
#check @JainFirst.Unconditional.ContinuationBoundaryWeights.compactPhysicalClassWeight_add
#check @JainFirst.Unconditional.CompactChainMaps.breaking_sum
#check @JainFirst.Unconditional.CompactChainMaps.fixed_matrix
#check @JainFirst.Unconditional.CompactChainMaps.negative_readback
#check @JainFirst.Unconditional.CompactChainMaps.positive_readback
#check @JainFirst.Unconditional.CompactChainMaps.negative_energy
#check @JainFirst.Unconditional.CompactChainMaps.positive_energy
#check @JainFirst.Unconditional.CompactChainMaps.OrbitData
#check @JainFirst.Unconditional.CompactChainMaps.physical_rays
#check @JainFirst.Native.StripAnalysis.growing_inverse_of_directional
#check @JainFirst.Unconditional.CompactChainMaps.fixed_regular_of_indexed
#check @JainFirst.Unconditional.CompactChainMaps.indexed_of_direction
#check @JainFirst.Unconditional.CompactChainMaps.rays_at_selection
#check @JainFirst.Unconditional.CompactChainMaps.Simultaneous
#check @JainFirst.Unconditional.CompactChainMaps.simultaneous_swap
#check @JainFirst.Unconditional.CompactChainMaps.orbit_at_end
#check @JainFirst.Unconditional.CompactChainMaps.forward_rays
#check @JainFirst.Unconditional.CompactChainMaps.ChainCount
#check @JainFirst.Unconditional.CompactChainMaps.OrbitFinite
#check @JainFirst.Unconditional.CompactChainMaps.forward_count
#check @JainFirst.Unconditional.CompactChainMaps.both_counts
#check @JainFirst.Unconditional.CompactChainMaps.upper_orbit_finite
#check @JainFirst.Unconditional.CompactChainMaps.ordinary_orbit_finite
#check @JainFirst.Unconditional.CompactChainMaps.image_orbit_finite
#check @JainFirst.Unconditional.CompactChainMaps.GoodEndpoint
#check @JainFirst.Unconditional.CompactChainMaps.ordinary_good
#check @JainFirst.Unconditional.CompactChainMaps.image_good
#check @JainFirst.Unconditional.CompactChainMaps.selected_good
#check @JainFirst.Unconditional.CompactChainMaps.GoodPair
#check @JainFirst.Unconditional.CompactChainMaps.physical_pairs
#check @JainFirst.Unconditional.CompactChainMaps.physical_calibration
#check @JainFirst.Unconditional.CompactChainMaps.trace_index
#check @JainFirst.Unconditional.CompactChainMaps.row_labels
#check @JainFirst.Unconditional.CompactChainMaps.coefficient
#check @JainFirst.Unconditional.CompactChainMaps.coefficient_add
#check @JainFirst.Unconditional.CompactChainMaps.row_coefficient
#check @JainFirst.Unconditional.CompactChainMaps.SelectedAt
#check @JainFirst.Unconditional.CompactChainMaps.Initial
#check @JainFirst.Unconditional.CompactChainMaps.selected_fixed
#check @JainFirst.Unconditional.CompactChainMaps.selected_rows
#check @JainFirst.Unconditional.CompactChainMaps.compact_chain_maps

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactChainMaps.Wind,
    `JainFirst.Unconditional.CompactChainMaps.Sides,
    `JainFirst.Unconditional.CompactChainMaps.Closed,
    `JainFirst.Unconditional.CompactChainMaps.Control,
    `JainFirst.Unconditional.CompactChainMaps.Residual,
    `JainFirst.Unconditional.CompactChainMaps.Norm,
    `JainFirst.Unconditional.CompactChainMaps.Upper,
    `JainFirst.Unconditional.CompactChainMaps.Energy,
    `JainFirst.Unconditional.CompactChainMaps.Face,
    `JainFirst.Unconditional.CompactChainMaps.Image,
    `JainFirst.Unconditional.CompactChainMaps.Measure,
    `JainFirst.Unconditional.CompactChainMaps.Autonomous,
    `JainFirst.Unconditional.CompactChainMaps.State,
    `JainFirst.Unconditional.CompactChainMaps.Tails,
    `JainFirst.Unconditional.CompactChainMaps.Levels,
    `JainFirst.Unconditional.CompactChainMaps.Extraction,
    `JainFirst.Unconditional.CompactChainMaps.Matched,
    `JainFirst.Unconditional.CompactChainMaps.Limit,
    `JainFirst.Unconditional.CompactChainMaps.Finite,
    `JainFirst.Unconditional.CompactChainMaps.Visits,
    `JainFirst.Unconditional.CompactChainMaps.Alternatives,
    `JainFirst.Unconditional.CompactChainMaps.Fibre,
    `JainFirst.Unconditional.CompactChainMaps.Weight,
    `JainFirst.Unconditional.CompactChainMaps.Shape,
    `JainFirst.Unconditional.CompactChainMaps.Cut,
    `JainFirst.Unconditional.CompactChainMaps.Recenter,
    `JainFirst.Unconditional.CompactChainMaps.Sew,
    `JainFirst.Unconditional.CompactChainMaps.Pair,
    `JainFirst.Unconditional.CompactChainMaps.Product,
    `JainFirst.Unconditional.CompactChainMaps.Supply,
    `JainFirst.Unconditional.CompactChainMaps.Character,
    `JainFirst.Unconditional.CompactChainMaps.Matrix,
    `JainFirst.Unconditional.CompactChainMaps.Readback,
    `JainFirst.Unconditional.CompactChainMaps.CollarEnergy,
    `JainFirst.Unconditional.CompactChainMaps.Bridge,
    `JainFirst.Unconditional.CompactChainMaps.Growing,
    `JainFirst.Unconditional.CompactChainMaps.RigidInverse,
    `JainFirst.Unconditional.CompactChainMaps.SelectedRay,
    `JainFirst.Unconditional.CompactChainMaps.Counts,
    `JainFirst.Unconditional.CompactChainMaps.ImageFinite,
    `JainFirst.Unconditional.CompactChainMaps.Endpoints,
    `JainFirst.Unconditional.CompactChainMaps.Pairs,
    `JainFirst.Unconditional.CompactChainMaps.Labels,
    `JainFirst.Unconditional.CompactChainMaps.Primary,
    `JainFirst.Unconditional.CompactChainMaps.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.FixedContinuationEnergy.EvenWinding,
      `JainFirst.Unconditional.CompactChainMaps.Wind, "definition"),
    (`JainFirst.Unconditional.FixedContinuationEnergy.EvenOn,
      `JainFirst.Unconditional.CompactChainMaps.Wind, "definition"),
    (`JainFirst.Unconditional.FixedContinuationEnergy.winding_of_support,
      `JainFirst.Unconditional.CompactChainMaps.Wind, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationEnergy.flow_even_winding,
      `JainFirst.Unconditional.CompactChainMaps.Wind, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationEnergy.vertex_even,
      `JainFirst.Unconditional.CompactChainMaps.Sides, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationEnergy.stage_even,
      `JainFirst.Unconditional.CompactChainMaps.Sides, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationEnergy.trace_even,
      `JainFirst.Unconditional.CompactChainMaps.Sides, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationEnergy.compact_even,
      `JainFirst.Unconditional.CompactChainMaps.Closed, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.flow_derivative_control,
      `JainFirst.Unconditional.CompactChainMaps.Control, "theorem"),
    (`JainFirst.Floer.V4.UpperTransport.pushTangent,
      `JainFirst.Unconditional.CompactChainMaps.Residual, "definition"),
    (`JainFirst.Floer.V4.UpperTransport.pushTangent_apply,
      `JainFirst.Unconditional.CompactChainMaps.Residual, "theorem"),
    (`JainFirst.Floer.V4.UpperTransport.pushTangent_symm,
      `JainFirst.Unconditional.CompactChainMaps.Residual, "theorem"),
    (`JainFirst.Floer.V4.UpperTransport.residual_forward,
      `JainFirst.Unconditional.CompactChainMaps.Residual, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.push_control,
      `JainFirst.Unconditional.CompactChainMaps.Norm, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.upper_regular,
      `JainFirst.Unconditional.CompactChainMaps.Upper, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit.compact_one_energy,
      `JainFirst.Unconditional.CompactChainMaps.Energy, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.end_jets,
      `JainFirst.Unconditional.CompactChainMaps.Face, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.EndRegular,
      `JainFirst.Unconditional.CompactChainMaps.Face, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.regular_identity,
      `JainFirst.Unconditional.CompactChainMaps.Face, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.swap,
      `JainFirst.Unconditional.CompactChainMaps.Face, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.supplied_swap,
      `JainFirst.Unconditional.CompactChainMaps.Face, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.image_regular,
      `JainFirst.Unconditional.CompactChainMaps.Image, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.regular_measure,
      `JainFirst.Unconditional.CompactChainMaps.Measure, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.Mark,
      `JainFirst.Unconditional.CompactChainMaps.Autonomous, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.autonomous_index,
      `JainFirst.Unconditional.CompactChainMaps.Autonomous, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.mark_iff_isolated,
      `JainFirst.Unconditional.CompactChainMaps.Autonomous, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.Indexed,
      `JainFirst.Unconditional.CompactChainMaps.State, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.index_reading,
      `JainFirst.Unconditional.CompactChainMaps.State, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.member_bound,
      `JainFirst.Unconditional.CompactChainMaps.State, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.OpenOrbit,
      `JainFirst.Unconditional.CompactChainMaps.Tails, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.EndReadings,
      `JainFirst.Unconditional.CompactChainMaps.Tails, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.readings,
      `JainFirst.Unconditional.CompactChainMaps.Tails, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.orbit_reading,
      `JainFirst.Unconditional.CompactChainMaps.Tails, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.read_levels,
      `JainFirst.Unconditional.CompactChainMaps.Levels, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.Transverse,
      `JainFirst.Unconditional.CompactChainMaps.Extraction, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.FrameData,
      `JainFirst.Unconditional.CompactChainMaps.Extraction, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.frame_data,
      `JainFirst.Unconditional.CompactChainMaps.Extraction, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.compact_carrier,
      `JainFirst.Unconditional.CompactChainMaps.Extraction, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.complete_end,
      `JainFirst.Unconditional.CompactChainMaps.Extraction, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.complete_member,
      `JainFirst.Unconditional.CompactChainMaps.Extraction, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.matched,
      `JainFirst.Unconditional.CompactChainMaps.Matched, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.central_limit,
      `JainFirst.Unconditional.CompactChainMaps.Limit, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.finite_member,
      `JainFirst.Unconditional.CompactChainMaps.Finite, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.Rigid,
      `JainFirst.Unconditional.CompactChainMaps.Visits, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.Trace,
      `JainFirst.Unconditional.CompactChainMaps.Visits, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.Visits,
      `JainFirst.Unconditional.CompactChainMaps.Visits, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.read_split,
      `JainFirst.Unconditional.CompactChainMaps.Visits, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.intact,
      `JainFirst.Unconditional.CompactChainMaps.Alternatives, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.compact_alternatives,
      `JainFirst.Unconditional.CompactChainMaps.Alternatives, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.fixed_point,
      `JainFirst.Unconditional.CompactChainMaps.Fibre, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.fixed_locus,
      `JainFirst.Unconditional.CompactChainMaps.Fibre, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.fixed_real,
      `JainFirst.Unconditional.CompactChainMaps.Fibre, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.fixed_countable,
      `JainFirst.Unconditional.CompactChainMaps.Fibre, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.fixed_weight,
      `JainFirst.Unconditional.CompactChainMaps.Weight, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.has_rep,
      `JainFirst.Unconditional.CompactChainMaps.Shape, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.rep,
      `JainFirst.Unconditional.CompactChainMaps.Shape, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.rep_eq,
      `JainFirst.Unconditional.CompactChainMaps.Shape, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.rep_open,
      `JainFirst.Unconditional.CompactChainMaps.Shape, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.rep_related,
      `JainFirst.Unconditional.CompactChainMaps.Shape, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.shape,
      `JainFirst.Unconditional.CompactChainMaps.Shape, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.same_end,
      `JainFirst.Unconditional.CompactChainMaps.Shape, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.Sees,
      `JainFirst.Unconditional.CompactChainMaps.Cut, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.fixed_cases,
      `JainFirst.Unconditional.CompactChainMaps.Cut, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.TailAt,
      `JainFirst.Unconditional.CompactChainMaps.Cut, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.fixed_cut,
      `JainFirst.Unconditional.CompactChainMaps.Cut, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.trace_rep,
      `JainFirst.Unconditional.CompactChainMaps.Recenter, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.hits,
      `JainFirst.Unconditional.CompactChainMaps.Recenter, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.good,
      `JainFirst.Unconditional.CompactChainMaps.Recenter, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.sewn_class,
      `JainFirst.Unconditional.CompactChainMaps.Sew, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.index_sum,
      `JainFirst.Unconditional.CompactChainMaps.Pair, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.member_rep,
      `JainFirst.Unconditional.CompactChainMaps.Pair, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.orbit_rep,
      `JainFirst.Unconditional.CompactChainMaps.Pair, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.output_product,
      `JainFirst.Unconditional.CompactChainMaps.Product, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.input_product,
      `JainFirst.Unconditional.CompactChainMaps.Product, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.ReadOrbit,
      `JainFirst.Unconditional.CompactChainMaps.Supply, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.Rays,
      `JainFirst.Unconditional.CompactChainMaps.Supply, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.output_tail,
      `JainFirst.Unconditional.CompactChainMaps.Supply, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.input_tail,
      `JainFirst.Unconditional.CompactChainMaps.Supply, "theorem"),
    (`JainFirst.Unconditional.ContinuationBoundaryWeights.compactPhysicalClassWeight_add,
      `JainFirst.Unconditional.CompactChainMaps.Character, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.breaking_sum,
      `JainFirst.Unconditional.CompactChainMaps.Matrix, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.fixed_matrix,
      `JainFirst.Unconditional.CompactChainMaps.Matrix, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.negative_readback,
      `JainFirst.Unconditional.CompactChainMaps.Readback, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.positive_readback,
      `JainFirst.Unconditional.CompactChainMaps.Readback, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.negative_energy,
      `JainFirst.Unconditional.CompactChainMaps.CollarEnergy, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.positive_energy,
      `JainFirst.Unconditional.CompactChainMaps.CollarEnergy, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.OrbitData,
      `JainFirst.Unconditional.CompactChainMaps.Bridge, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.physical_rays,
      `JainFirst.Unconditional.CompactChainMaps.Bridge, "theorem"),
    (`JainFirst.Native.StripAnalysis.growing_inverse_of_directional,
      `JainFirst.Unconditional.CompactChainMaps.Growing, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.fixed_regular_of_indexed,
      `JainFirst.Unconditional.CompactChainMaps.RigidInverse, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.indexed_of_direction,
      `JainFirst.Unconditional.CompactChainMaps.RigidInverse, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.rays_at_selection,
      `JainFirst.Unconditional.CompactChainMaps.SelectedRay, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.Simultaneous,
      `JainFirst.Unconditional.CompactChainMaps.SelectedRay, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.simultaneous_swap,
      `JainFirst.Unconditional.CompactChainMaps.SelectedRay, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.orbit_at_end,
      `JainFirst.Unconditional.CompactChainMaps.SelectedRay, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.forward_rays,
      `JainFirst.Unconditional.CompactChainMaps.SelectedRay, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.ChainCount,
      `JainFirst.Unconditional.CompactChainMaps.Counts, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.OrbitFinite,
      `JainFirst.Unconditional.CompactChainMaps.Counts, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.forward_count,
      `JainFirst.Unconditional.CompactChainMaps.Counts, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.both_counts,
      `JainFirst.Unconditional.CompactChainMaps.Counts, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.upper_orbit_finite,
      `JainFirst.Unconditional.CompactChainMaps.ImageFinite, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.ordinary_orbit_finite,
      `JainFirst.Unconditional.CompactChainMaps.ImageFinite, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.image_orbit_finite,
      `JainFirst.Unconditional.CompactChainMaps.ImageFinite, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.GoodEndpoint,
      `JainFirst.Unconditional.CompactChainMaps.Endpoints, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.ordinary_good,
      `JainFirst.Unconditional.CompactChainMaps.Endpoints, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.image_good,
      `JainFirst.Unconditional.CompactChainMaps.Endpoints, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.selected_good,
      `JainFirst.Unconditional.CompactChainMaps.Endpoints, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.GoodPair,
      `JainFirst.Unconditional.CompactChainMaps.Pairs, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.physical_pairs,
      `JainFirst.Unconditional.CompactChainMaps.Pairs, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.physical_calibration,
      `JainFirst.Unconditional.CompactChainMaps.Pairs, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.trace_index,
      `JainFirst.Unconditional.CompactChainMaps.Labels, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.row_labels,
      `JainFirst.Unconditional.CompactChainMaps.Labels, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.coefficient,
      `JainFirst.Unconditional.CompactChainMaps.Labels, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.coefficient_add,
      `JainFirst.Unconditional.CompactChainMaps.Labels, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.row_coefficient,
      `JainFirst.Unconditional.CompactChainMaps.Labels, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.SelectedAt,
      `JainFirst.Unconditional.CompactChainMaps.Primary, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.Initial,
      `JainFirst.Unconditional.CompactChainMaps.Primary, "definition"),
    (`JainFirst.Unconditional.CompactChainMaps.selected_fixed,
      `JainFirst.Unconditional.CompactChainMaps.Primary, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.selected_rows,
      `JainFirst.Unconditional.CompactChainMaps.Primary, "theorem"),
    (`JainFirst.Unconditional.CompactChainMaps.compact_chain_maps,
      `JainFirst.Unconditional.CompactChainMaps.Paper, "theorem")]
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
    logInfo m!"COMPACT_CHAIN_MAPS_AXIOMS {row.compress}"
  logInfo m!"COMPACT_CHAIN_MAPS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
