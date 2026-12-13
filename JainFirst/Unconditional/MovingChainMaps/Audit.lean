module

public import JainFirst.Unconditional.MovingChainMaps.Algebra
import all JainFirst.Unconditional.MovingChainMaps.Algebra
public import JainFirst.Unconditional.MovingChainMaps.Budget
import all JainFirst.Unconditional.MovingChainMaps.Budget
public import JainFirst.Unconditional.MovingChainMaps.Parity
import all JainFirst.Unconditional.MovingChainMaps.Parity
public import JainFirst.Unconditional.MovingChainMaps.Orbit
import all JainFirst.Unconditional.MovingChainMaps.Orbit
public import JainFirst.Unconditional.MovingChainMaps.Levels
import all JainFirst.Unconditional.MovingChainMaps.Levels
public import JainFirst.Unconditional.MovingChainMaps.Energy
import all JainFirst.Unconditional.MovingChainMaps.Energy
public import JainFirst.Unconditional.MovingChainMaps.Charge
import all JainFirst.Unconditional.MovingChainMaps.Charge
public import JainFirst.Unconditional.MovingChainMaps.Read
import all JainFirst.Unconditional.MovingChainMaps.Read
public import JainFirst.Unconditional.MovingChainMaps.Shift
import all JainFirst.Unconditional.MovingChainMaps.Shift
public import JainFirst.Unconditional.MovingChainMaps.Two
import all JainFirst.Unconditional.MovingChainMaps.Two
public import JainFirst.Unconditional.MovingChainMaps.Unbroken
import all JainFirst.Unconditional.MovingChainMaps.Unbroken
public import JainFirst.Unconditional.MovingChainMaps.Visits
import all JainFirst.Unconditional.MovingChainMaps.Visits
public import JainFirst.Unconditional.MovingChainMaps.Alternatives
import all JainFirst.Unconditional.MovingChainMaps.Alternatives
public import JainFirst.Unconditional.MovingChainMaps.Chart
import all JainFirst.Unconditional.MovingChainMaps.Chart
public import JainFirst.Unconditional.MovingChainMaps.Fibre
import all JainFirst.Unconditional.MovingChainMaps.Fibre
public import JainFirst.Unconditional.MovingChainMaps.Weight
import all JainFirst.Unconditional.MovingChainMaps.Weight
public import JainFirst.Unconditional.MovingChainMaps.Identify
import all JainFirst.Unconditional.MovingChainMaps.Identify
public import JainFirst.Unconditional.MovingChainMaps.Cut
import all JainFirst.Unconditional.MovingChainMaps.Cut
public import JainFirst.Unconditional.MovingChainMaps.Index
import all JainFirst.Unconditional.MovingChainMaps.Index
public import JainFirst.Unconditional.MovingChainMaps.Paired
import all JainFirst.Unconditional.MovingChainMaps.Paired
public import JainFirst.Unconditional.MovingChainMaps.Installed
import all JainFirst.Unconditional.MovingChainMaps.Installed
public import JainFirst.Unconditional.MovingChainMaps.Product
import all JainFirst.Unconditional.MovingChainMaps.Product
public import JainFirst.Unconditional.MovingChainMaps.Coherent
import all JainFirst.Unconditional.MovingChainMaps.Coherent
public import JainFirst.Unconditional.MovingChainMaps.Recenter
import all JainFirst.Unconditional.MovingChainMaps.Recenter
public import JainFirst.Unconditional.MovingChainMaps.Supply
import all JainFirst.Unconditional.MovingChainMaps.Supply
public import JainFirst.Unconditional.MovingChainMaps.Matrix
import all JainFirst.Unconditional.MovingChainMaps.Matrix
public import JainFirst.Unconditional.MovingChainMaps.Continuity
import all JainFirst.Unconditional.MovingChainMaps.Continuity
public import JainFirst.Unconditional.MovingChainMaps.Slice
import all JainFirst.Unconditional.MovingChainMaps.Slice
public import JainFirst.Unconditional.MovingChainMaps.Traces
import all JainFirst.Unconditional.MovingChainMaps.Traces
public import JainFirst.Unconditional.MovingChainMaps.Profile
import all JainFirst.Unconditional.MovingChainMaps.Profile
public import JainFirst.Unconditional.MovingChainMaps.Rays
import all JainFirst.Unconditional.MovingChainMaps.Rays
public import JainFirst.Unconditional.MovingChainMaps.Reindex
import all JainFirst.Unconditional.MovingChainMaps.Reindex
public import JainFirst.Unconditional.MovingChainMaps.Pull
import all JainFirst.Unconditional.MovingChainMaps.Pull
public import JainFirst.Unconditional.MovingChainMaps.RayInput
import all JainFirst.Unconditional.MovingChainMaps.RayInput
public import JainFirst.Unconditional.MovingChainMaps.RayOutput
import all JainFirst.Unconditional.MovingChainMaps.RayOutput
public import JainFirst.Unconditional.MovingChainMaps.Edges
import all JainFirst.Unconditional.MovingChainMaps.Edges
public import JainFirst.Unconditional.MovingChainMaps.Together
import all JainFirst.Unconditional.MovingChainMaps.Together
public import JainFirst.Unconditional.MovingChainMaps.Change
import all JainFirst.Unconditional.MovingChainMaps.Change
public import JainFirst.Unconditional.MovingChainMaps.Direct
import all JainFirst.Unconditional.MovingChainMaps.Direct
public import JainFirst.Unconditional.MovingChainMaps.Coordinates
import all JainFirst.Unconditional.MovingChainMaps.Coordinates
public import JainFirst.Unconditional.MovingChainMaps.Paper
import all JainFirst.Unconditional.MovingChainMaps.Paper
import Lean

/-! Audit the two original comparison counts and their chain-map identities. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.MovingChainMaps.Breaks
#check @JainFirst.Unconditional.MovingChainMaps.weight
#check @JainFirst.Unconditional.MovingChainMaps.sum_breaks
#check @JainFirst.Unconditional.MovingChainMaps.chain_map_of_sum
#check @JainFirst.Unconditional.FixedContinuationFiniteness.one_limit_by_cancellation
#check @JainFirst.Unconditional.FixedContinuationFiniteness.one_index_exhausted
#check @JainFirst.Unconditional.FixedContinuationFiniteness.single_level
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_index_parity
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.identified_tail
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.identified_level
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.index_one_energy
#check @JainFirst.Unconditional.FixedContinuationFiniteness.no_lost_charge
#check @JainFirst.Unconditional.FixedContinuationFiniteness.no_level_punctures
#check @JainFirst.Unconditional.FixedContinuationFiniteness.smooth_of_real
#check @JainFirst.Unconditional.FixedContinuationFiniteness.smooth_central
#check @JainFirst.Unconditional.FixedContinuationFiniteness.smooth_escaping
#check @JainFirst.Unconditional.FixedContinuationFiniteness.translate_jet
#check @JainFirst.Unconditional.FixedContinuationFiniteness.recenter_smooth
#check @JainFirst.Unconditional.FixedContinuationFiniteness.single_mass
#check @JainFirst.Unconditional.FixedContinuationFiniteness.two_levels
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_unbroken
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.ReadsComparison
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.VisitsComparison
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.read_breaking
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_intact
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_alternatives
#check @JainFirst.Unconditional.MovingChainMaps.in_same_chart
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparisonPoint
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparisonLocus
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_real
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_second_countable
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.ComparisonWeight
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_weight
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparisonShape
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.same_comparison_end
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.SeesBreak
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.carrier_cases
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.HasBreakingTail
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_cut
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.ComparisonPair
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_corrected_index
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_output
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_input
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_tracked
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_output_weight
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_input_weight
#check @JainFirst.Unconditional.MovingChainMaps.Corrected
#check @JainFirst.Unconditional.MovingChainMaps.IsNativeEnergy
#check @JainFirst.Unconditional.MovingChainMaps.Coherent
#check @JainFirst.Unconditional.MovingChainMaps.CoveredRay
#check @JainFirst.Unconditional.MovingChainMaps.coherent_ray
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_energy
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.visit_recenter
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_hits
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_good
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.NegativeComparisonRay
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.PositiveComparisonRay
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_output_tail
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_input_tail
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.HasRays
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_breaking_sum
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_matrix
#check @JainFirst.Unconditional.MovingChainMaps.coherent_supplied
#check @JainFirst.Unconditional.MovingChainMaps.covered_ray_of_slice
#check @JainFirst.Unconditional.MovingChainMaps.comparison_traces
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_profile_index
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.atInputStrip
#check @JainFirst.Unconditional.MovingChainMaps.MovingRayData
#check @JainFirst.Unconditional.MovingChainMaps.negative_ray_data
#check @JainFirst.Unconditional.MovingChainMaps.positive_ray_data
#check @JainFirst.Unconditional.MovingChainMaps.relabel_count
#check @JainFirst.Unconditional.MovingChainMaps.conjugate_map
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.inputRelabel
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.outputRelabel
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_reverse
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_positive_ray
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_negative_ray
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_rays
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_both
#check @JainFirst.Unconditional.MovingChainMaps.change_pair
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_two_profiles
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_in_coordinates
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.identifiedOutgoing
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_chain_maps

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.MovingChainMaps.Algebra,
    `JainFirst.Unconditional.MovingChainMaps.Budget,
    `JainFirst.Unconditional.MovingChainMaps.Parity,
    `JainFirst.Unconditional.MovingChainMaps.Orbit,
    `JainFirst.Unconditional.MovingChainMaps.Levels,
    `JainFirst.Unconditional.MovingChainMaps.Energy,
    `JainFirst.Unconditional.MovingChainMaps.Charge,
    `JainFirst.Unconditional.MovingChainMaps.Read,
    `JainFirst.Unconditional.MovingChainMaps.Shift,
    `JainFirst.Unconditional.MovingChainMaps.Two,
    `JainFirst.Unconditional.MovingChainMaps.Unbroken,
    `JainFirst.Unconditional.MovingChainMaps.Visits,
    `JainFirst.Unconditional.MovingChainMaps.Alternatives,
    `JainFirst.Unconditional.MovingChainMaps.Chart,
    `JainFirst.Unconditional.MovingChainMaps.Fibre,
    `JainFirst.Unconditional.MovingChainMaps.Weight,
    `JainFirst.Unconditional.MovingChainMaps.Identify,
    `JainFirst.Unconditional.MovingChainMaps.Cut,
    `JainFirst.Unconditional.MovingChainMaps.Index,
    `JainFirst.Unconditional.MovingChainMaps.Paired,
    `JainFirst.Unconditional.MovingChainMaps.Installed,
    `JainFirst.Unconditional.MovingChainMaps.Product,
    `JainFirst.Unconditional.MovingChainMaps.Coherent,
    `JainFirst.Unconditional.MovingChainMaps.Recenter,
    `JainFirst.Unconditional.MovingChainMaps.Supply,
    `JainFirst.Unconditional.MovingChainMaps.Matrix,
    `JainFirst.Unconditional.MovingChainMaps.Continuity,
    `JainFirst.Unconditional.MovingChainMaps.Slice,
    `JainFirst.Unconditional.MovingChainMaps.Traces,
    `JainFirst.Unconditional.MovingChainMaps.Profile,
    `JainFirst.Unconditional.MovingChainMaps.Rays,
    `JainFirst.Unconditional.MovingChainMaps.Reindex,
    `JainFirst.Unconditional.MovingChainMaps.Pull,
    `JainFirst.Unconditional.MovingChainMaps.RayInput,
    `JainFirst.Unconditional.MovingChainMaps.RayOutput,
    `JainFirst.Unconditional.MovingChainMaps.Edges,
    `JainFirst.Unconditional.MovingChainMaps.Together,
    `JainFirst.Unconditional.MovingChainMaps.Change,
    `JainFirst.Unconditional.MovingChainMaps.Direct,
    `JainFirst.Unconditional.MovingChainMaps.Coordinates,
    `JainFirst.Unconditional.MovingChainMaps.Paper]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.MovingChainMaps.Breaks,
      `JainFirst.Unconditional.MovingChainMaps.Algebra, "definition"),
    (`JainFirst.Unconditional.MovingChainMaps.weight,
      `JainFirst.Unconditional.MovingChainMaps.Algebra, "definition"),
    (`JainFirst.Unconditional.MovingChainMaps.sum_breaks,
      `JainFirst.Unconditional.MovingChainMaps.Algebra, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.chain_map_of_sum,
      `JainFirst.Unconditional.MovingChainMaps.Algebra, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.one_limit_by_cancellation,
      `JainFirst.Unconditional.MovingChainMaps.Budget, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.one_index_exhausted,
      `JainFirst.Unconditional.MovingChainMaps.Budget, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.single_level,
      `JainFirst.Unconditional.MovingChainMaps.Budget, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_index_parity,
      `JainFirst.Unconditional.MovingChainMaps.Parity, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.identified_tail,
      `JainFirst.Unconditional.MovingChainMaps.Orbit, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.identified_level,
      `JainFirst.Unconditional.MovingChainMaps.Levels, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.index_one_energy,
      `JainFirst.Unconditional.MovingChainMaps.Energy, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.no_lost_charge,
      `JainFirst.Unconditional.MovingChainMaps.Charge, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.no_level_punctures,
      `JainFirst.Unconditional.MovingChainMaps.Charge, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.smooth_of_real,
      `JainFirst.Unconditional.MovingChainMaps.Read, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.smooth_central,
      `JainFirst.Unconditional.MovingChainMaps.Read, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.smooth_escaping,
      `JainFirst.Unconditional.MovingChainMaps.Read, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.translate_jet,
      `JainFirst.Unconditional.MovingChainMaps.Shift, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.recenter_smooth,
      `JainFirst.Unconditional.MovingChainMaps.Shift, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.single_mass,
      `JainFirst.Unconditional.MovingChainMaps.Two, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.two_levels,
      `JainFirst.Unconditional.MovingChainMaps.Two, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_unbroken,
      `JainFirst.Unconditional.MovingChainMaps.Unbroken, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.ReadsComparison,
      `JainFirst.Unconditional.MovingChainMaps.Visits, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.VisitsComparison,
      `JainFirst.Unconditional.MovingChainMaps.Visits, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.read_breaking,
      `JainFirst.Unconditional.MovingChainMaps.Visits, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_intact,
      `JainFirst.Unconditional.MovingChainMaps.Alternatives, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_alternatives,
      `JainFirst.Unconditional.MovingChainMaps.Alternatives, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.in_same_chart,
      `JainFirst.Unconditional.MovingChainMaps.Chart, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparisonPoint,
      `JainFirst.Unconditional.MovingChainMaps.Fibre, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparisonLocus,
      `JainFirst.Unconditional.MovingChainMaps.Fibre, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_real,
      `JainFirst.Unconditional.MovingChainMaps.Fibre, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_second_countable,
      `JainFirst.Unconditional.MovingChainMaps.Fibre, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.ComparisonWeight,
      `JainFirst.Unconditional.MovingChainMaps.Weight, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_weight,
      `JainFirst.Unconditional.MovingChainMaps.Weight, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparisonShape,
      `JainFirst.Unconditional.MovingChainMaps.Identify, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.same_comparison_end,
      `JainFirst.Unconditional.MovingChainMaps.Identify, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SeesBreak,
      `JainFirst.Unconditional.MovingChainMaps.Cut, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.carrier_cases,
      `JainFirst.Unconditional.MovingChainMaps.Cut, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.HasBreakingTail,
      `JainFirst.Unconditional.MovingChainMaps.Cut, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_cut,
      `JainFirst.Unconditional.MovingChainMaps.Cut, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.ComparisonPair,
      `JainFirst.Unconditional.MovingChainMaps.Index, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_corrected_index,
      `JainFirst.Unconditional.MovingChainMaps.Index, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_output,
      `JainFirst.Unconditional.MovingChainMaps.Paired, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_input,
      `JainFirst.Unconditional.MovingChainMaps.Paired, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_tracked,
      `JainFirst.Unconditional.MovingChainMaps.Installed, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_output_weight,
      `JainFirst.Unconditional.MovingChainMaps.Product, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_input_weight,
      `JainFirst.Unconditional.MovingChainMaps.Product, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.Corrected,
      `JainFirst.Unconditional.MovingChainMaps.Coherent, "definition"),
    (`JainFirst.Unconditional.MovingChainMaps.IsNativeEnergy,
      `JainFirst.Unconditional.MovingChainMaps.Coherent, "definition"),
    (`JainFirst.Unconditional.MovingChainMaps.Coherent,
      `JainFirst.Unconditional.MovingChainMaps.Coherent, "definition"),
    (`JainFirst.Unconditional.MovingChainMaps.CoveredRay,
      `JainFirst.Unconditional.MovingChainMaps.Coherent, "definition"),
    (`JainFirst.Unconditional.MovingChainMaps.coherent_ray,
      `JainFirst.Unconditional.MovingChainMaps.Coherent, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_energy,
      `JainFirst.Unconditional.MovingChainMaps.Recenter, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.visit_recenter,
      `JainFirst.Unconditional.MovingChainMaps.Recenter, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_hits,
      `JainFirst.Unconditional.MovingChainMaps.Recenter, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_good,
      `JainFirst.Unconditional.MovingChainMaps.Recenter, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.NegativeComparisonRay,
      `JainFirst.Unconditional.MovingChainMaps.Supply, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.PositiveComparisonRay,
      `JainFirst.Unconditional.MovingChainMaps.Supply, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_output_tail,
      `JainFirst.Unconditional.MovingChainMaps.Supply, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_input_tail,
      `JainFirst.Unconditional.MovingChainMaps.Supply, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.HasRays,
      `JainFirst.Unconditional.MovingChainMaps.Matrix, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_breaking_sum,
      `JainFirst.Unconditional.MovingChainMaps.Matrix, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_matrix,
      `JainFirst.Unconditional.MovingChainMaps.Matrix, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.coherent_supplied,
      `JainFirst.Unconditional.MovingChainMaps.Continuity, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.covered_ray_of_slice,
      `JainFirst.Unconditional.MovingChainMaps.Slice, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.comparison_traces,
      `JainFirst.Unconditional.MovingChainMaps.Traces, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_profile_index,
      `JainFirst.Unconditional.MovingChainMaps.Profile, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.atInputStrip,
      `JainFirst.Unconditional.MovingChainMaps.Profile, "definition"),
    (`JainFirst.Unconditional.MovingChainMaps.MovingRayData,
      `JainFirst.Unconditional.MovingChainMaps.Rays, "inductive"),
    (`JainFirst.Unconditional.MovingChainMaps.negative_ray_data,
      `JainFirst.Unconditional.MovingChainMaps.Rays, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.positive_ray_data,
      `JainFirst.Unconditional.MovingChainMaps.Rays, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.relabel_count,
      `JainFirst.Unconditional.MovingChainMaps.Reindex, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.conjugate_map,
      `JainFirst.Unconditional.MovingChainMaps.Reindex, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.inputRelabel,
      `JainFirst.Unconditional.MovingChainMaps.Pull, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.outputRelabel,
      `JainFirst.Unconditional.MovingChainMaps.Pull, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_reverse,
      `JainFirst.Unconditional.MovingChainMaps.Pull, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_positive_ray,
      `JainFirst.Unconditional.MovingChainMaps.RayInput, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_negative_ray,
      `JainFirst.Unconditional.MovingChainMaps.RayOutput, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparison_rays,
      `JainFirst.Unconditional.MovingChainMaps.Edges, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_both,
      `JainFirst.Unconditional.MovingChainMaps.Together, "theorem"),
    (`JainFirst.Unconditional.MovingChainMaps.change_pair,
      `JainFirst.Unconditional.MovingChainMaps.Change, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_two_profiles,
      `JainFirst.Unconditional.MovingChainMaps.Direct, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.compare_in_coordinates,
      `JainFirst.Unconditional.MovingChainMaps.Coordinates, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.identifiedOutgoing,
      `JainFirst.Unconditional.MovingChainMaps.Paper, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.moving_chain_maps,
      `JainFirst.Unconditional.MovingChainMaps.Paper, "theorem")]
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
    logInfo m!"MOVING_CHAIN_MAPS_AXIOMS {row.compress}"
  logInfo m!"MOVING_CHAIN_MAPS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
