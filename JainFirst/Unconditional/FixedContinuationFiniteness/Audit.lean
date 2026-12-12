module

public import JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum
import all JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum
public import JainFirst.Unconditional.FixedContinuationFiniteness.MassVanish
import all JainFirst.Unconditional.FixedContinuationFiniteness.MassVanish
public import JainFirst.Unconditional.FixedContinuationFiniteness.CentralMass
import all JainFirst.Unconditional.FixedContinuationFiniteness.CentralMass
public import JainFirst.Unconditional.FixedContinuationFiniteness.Exhaust
import all JainFirst.Unconditional.FixedContinuationFiniteness.Exhaust
public import JainFirst.Unconditional.FixedContinuationFiniteness.Collapse
import all JainFirst.Unconditional.FixedContinuationFiniteness.Collapse
public import JainFirst.Unconditional.FixedContinuationFiniteness.Separated
import all JainFirst.Unconditional.FixedContinuationFiniteness.Separated
public import JainFirst.Unconditional.FixedContinuationFiniteness.Rays
import all JainFirst.Unconditional.FixedContinuationFiniteness.Rays
public import JainFirst.Unconditional.FixedContinuationFiniteness.Square
import all JainFirst.Unconditional.FixedContinuationFiniteness.Square
public import JainFirst.Unconditional.FixedContinuationFiniteness.Isolation
import all JainFirst.Unconditional.FixedContinuationFiniteness.Isolation
public import JainFirst.Unconditional.FixedContinuationFiniteness.Finite
import all JainFirst.Unconditional.FixedContinuationFiniteness.Finite
public import JainFirst.Unconditional.FixedContinuationFiniteness.Rigidity
import all JainFirst.Unconditional.FixedContinuationFiniteness.Rigidity
public import JainFirst.Unconditional.FixedContinuationFiniteness.Transition
import all JainFirst.Unconditional.FixedContinuationFiniteness.Transition
public import JainFirst.Unconditional.FixedContinuationFiniteness.Band
import all JainFirst.Unconditional.FixedContinuationFiniteness.Band
public import JainFirst.Unconditional.FixedContinuationFiniteness.SelectedArea
import all JainFirst.Unconditional.FixedContinuationFiniteness.SelectedArea
public import JainFirst.Unconditional.FixedContinuationFiniteness.RelativeArea
import all JainFirst.Unconditional.FixedContinuationFiniteness.RelativeArea
public import JainFirst.Unconditional.FixedContinuationFiniteness.Corrections
import all JainFirst.Unconditional.FixedContinuationFiniteness.Corrections
public import JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation
import all JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation
public import JainFirst.Unconditional.FixedContinuationFiniteness.SelectedBalance
import all JainFirst.Unconditional.FixedContinuationFiniteness.SelectedBalance
public import JainFirst.Unconditional.FixedContinuationFiniteness.ZeroBalance
import all JainFirst.Unconditional.FixedContinuationFiniteness.ZeroBalance
public import JainFirst.Unconditional.FixedContinuationFiniteness.ChainArea
import all JainFirst.Unconditional.FixedContinuationFiniteness.ChainArea
public import JainFirst.Unconditional.FixedContinuationFiniteness.Autonomous
import all JainFirst.Unconditional.FixedContinuationFiniteness.Autonomous
public import JainFirst.Unconditional.FixedContinuationFiniteness.CentralReading
import all JainFirst.Unconditional.FixedContinuationFiniteness.CentralReading
public import JainFirst.Unconditional.FixedContinuationFiniteness.EndReading
import all JainFirst.Unconditional.FixedContinuationFiniteness.EndReading
public import JainFirst.Unconditional.FixedContinuationFiniteness.BandLimit
import all JainFirst.Unconditional.FixedContinuationFiniteness.BandLimit
public import JainFirst.Unconditional.FixedContinuationFiniteness.ReadLevel
import all JainFirst.Unconditional.FixedContinuationFiniteness.ReadLevel
public import JainFirst.Unconditional.FixedContinuationFiniteness.EnergyIdentity
import all JainFirst.Unconditional.FixedContinuationFiniteness.EnergyIdentity
public import JainFirst.Unconditional.FixedContinuationFiniteness.Constant
import all JainFirst.Unconditional.FixedContinuationFiniteness.Constant
public import JainFirst.Unconditional.FixedContinuationFiniteness.MovingFinite
import all JainFirst.Unconditional.FixedContinuationFiniteness.MovingFinite
public import JainFirst.Unconditional.FixedContinuationFiniteness.Pairs
import all JainFirst.Unconditional.FixedContinuationFiniteness.Pairs
public import JainFirst.Unconditional.FixedContinuationFiniteness.Weight
import all JainFirst.Unconditional.FixedContinuationFiniteness.Weight
public import JainFirst.Unconditional.FixedContinuationFiniteness.Literal
import all JainFirst.Unconditional.FixedContinuationFiniteness.Literal
public import JainFirst.Unconditional.FixedContinuationFiniteness.Row
import all JainFirst.Unconditional.FixedContinuationFiniteness.Row
public import JainFirst.Unconditional.FixedContinuationFiniteness.Uniform
import all JainFirst.Unconditional.FixedContinuationFiniteness.Uniform
public import JainFirst.Unconditional.FixedContinuationFiniteness.Composition
import all JainFirst.Unconditional.FixedContinuationFiniteness.Composition
public import JainFirst.Unconditional.FixedContinuationFiniteness.Application
import all JainFirst.Unconditional.FixedContinuationFiniteness.Application
import Lean

/-! Audit the entire fixed-continuation finiteness proof and the uniform moving composition estimate. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.FixedContinuationFiniteness.levelEnergy
#check @JainFirst.Unconditional.FixedContinuationFiniteness.level_sum_le
#check @JainFirst.Unconditional.FixedContinuationFiniteness.level_sum_le_limit
#check @JainFirst.Unconditional.FixedContinuationFiniteness.moving_mass_vanishes
#check @JainFirst.Unconditional.FixedContinuationFiniteness.central_density_ae
#check @JainFirst.Unconditional.FixedContinuationFiniteness.vanishing_charge
#check @JainFirst.Unconditional.FixedContinuationFiniteness.no_escaping_level
#check @JainFirst.Unconditional.FixedContinuationFiniteness.no_central_punctures
#check @JainFirst.Unconditional.FixedContinuationFiniteness.zero_indices
#check @JainFirst.Unconditional.FixedContinuationFiniteness.energy_at_center
#check @JainFirst.Unconditional.FixedContinuationFiniteness.unbroken_paths
#check @JainFirst.Unconditional.FixedContinuationFiniteness.UniformEnd
#check @JainFirst.Unconditional.FixedContinuationFiniteness.uniform_of_separated
#check @JainFirst.Unconditional.FixedContinuationFiniteness.uniform_tails
#check @JainFirst.Unconditional.FixedContinuationFiniteness.on_rectangles
#check @JainFirst.Unconditional.FixedContinuationFiniteness.square_convergence
#check @JainFirst.Unconditional.FixedContinuationFiniteness.isolated_regular_zero
#check @JainFirst.Unconditional.FixedContinuationFiniteness.isolated_native_map
#check @JainFirst.Unconditional.FixedContinuationFiniteness.Isolated
#check @JainFirst.Unconditional.FixedContinuationFiniteness.equal_eventually
#check @JainFirst.Unconditional.FixedContinuationFiniteness.finite_from_extraction
#check @JainFirst.Unconditional.FixedContinuationFiniteness.limit_of_mass
#check @JainFirst.Unconditional.FixedContinuationFiniteness.eventual_equality
#check @JainFirst.Unconditional.FixedContinuationFiniteness.transition_along
#check @JainFirst.Unconditional.FixedContinuationFiniteness.area_of_cap_cuts
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.endPrimitive
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.bandTerm
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.area_and_boundary
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_energy_exact
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.relative_energy_exact
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.support_area
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.corrected_sewn_area
#check @JainFirst.Unconditional.FixedContinuationFiniteness.limit_by_cancellation
#check @JainFirst.Unconditional.FixedContinuationFiniteness.left
#check @JainFirst.Unconditional.FixedContinuationFiniteness.right
#check @JainFirst.Unconditional.FixedContinuationFiniteness.left_out
#check @JainFirst.Unconditional.FixedContinuationFiniteness.right_in
#check @JainFirst.Unconditional.FixedContinuationFiniteness.adjacent
#check @JainFirst.Unconditional.FixedContinuationFiniteness.left_center
#check @JainFirst.Unconditional.FixedContinuationFiniteness.right_center
#check @JainFirst.Unconditional.FixedContinuationFiniteness.left_end
#check @JainFirst.Unconditional.FixedContinuationFiniteness.right_end
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.finish_side
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.start_side
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparisonCost
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_energy_balance
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.autonomous_energy_balance
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.matched_area_from_indices
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.autonomous_relabel
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.autonomous_reading
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.central_reading
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.energy_of_tail
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.same_profile
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_band_limit
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.matched_level
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.matched_energy_identity
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.matched_sequence_constant
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.finite_selected_comparison
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.nextStart
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.nextStart_path
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.RigidPairs
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.finite_rigidPairs
#check @JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity.select_members_below_one
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.LiteralSplice
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.literalSplice_exists
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.literalSplice_bound
#check @JainFirst.Unconditional.FixedContinuationFiniteness.uniform_physical_bound
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.SelectedSplices
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedSplices_exist
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.uniform_moving_composition
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.literalSplice_admissible
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum,
    `JainFirst.Unconditional.FixedContinuationFiniteness.MassVanish,
    `JainFirst.Unconditional.FixedContinuationFiniteness.CentralMass,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Exhaust,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Collapse,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Separated,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Rays,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Square,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Isolation,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Finite,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Rigidity,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Transition,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Band,
    `JainFirst.Unconditional.FixedContinuationFiniteness.SelectedArea,
    `JainFirst.Unconditional.FixedContinuationFiniteness.RelativeArea,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Corrections,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation,
    `JainFirst.Unconditional.FixedContinuationFiniteness.SelectedBalance,
    `JainFirst.Unconditional.FixedContinuationFiniteness.ZeroBalance,
    `JainFirst.Unconditional.FixedContinuationFiniteness.ChainArea,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Autonomous,
    `JainFirst.Unconditional.FixedContinuationFiniteness.CentralReading,
    `JainFirst.Unconditional.FixedContinuationFiniteness.EndReading,
    `JainFirst.Unconditional.FixedContinuationFiniteness.BandLimit,
    `JainFirst.Unconditional.FixedContinuationFiniteness.ReadLevel,
    `JainFirst.Unconditional.FixedContinuationFiniteness.EnergyIdentity,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Constant,
    `JainFirst.Unconditional.FixedContinuationFiniteness.MovingFinite,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Pairs,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Weight,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Literal,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Row,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Uniform,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Composition,
    `JainFirst.Unconditional.FixedContinuationFiniteness.Application]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.FixedContinuationFiniteness.levelEnergy,
      `JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum, "definition"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.level_sum_le,
      `JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.level_sum_le_limit,
      `JainFirst.Unconditional.FixedContinuationFiniteness.EnergySum, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.moving_mass_vanishes,
      `JainFirst.Unconditional.FixedContinuationFiniteness.MassVanish, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.central_density_ae,
      `JainFirst.Unconditional.FixedContinuationFiniteness.CentralMass, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.vanishing_charge,
      `JainFirst.Unconditional.FixedContinuationFiniteness.CentralMass, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.no_escaping_level,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Exhaust, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.no_central_punctures,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Exhaust, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.zero_indices,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Collapse, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.energy_at_center,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Collapse, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.unbroken_paths,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Collapse, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.UniformEnd,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Separated, "definition"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.uniform_of_separated,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Separated, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.uniform_tails,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Rays, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.on_rectangles,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Square, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.square_convergence,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Square, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.isolated_regular_zero,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Isolation, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.isolated_native_map,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Isolation, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.Isolated,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Finite, "definition"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.equal_eventually,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Finite, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.finite_from_extraction,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Finite, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.limit_of_mass,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Rigidity, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.eventual_equality,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Rigidity, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.transition_along,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Transition, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.area_of_cap_cuts,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Transition, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.endPrimitive,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Band, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.bandTerm,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Band, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.area_and_boundary,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Band, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_energy_exact,
      `JainFirst.Unconditional.FixedContinuationFiniteness.SelectedArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.relative_energy_exact,
      `JainFirst.Unconditional.FixedContinuationFiniteness.RelativeArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.support_area,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Corrections, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.corrected_sewn_area,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Corrections, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.limit_by_cancellation,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.left,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "definition"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.right,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "definition"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.left_out,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.right_in,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.adjacent,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.left_center,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.right_center,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.left_end,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.right_end,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.finish_side,
      `JainFirst.Unconditional.FixedContinuationFiniteness.SelectedBalance, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.start_side,
      `JainFirst.Unconditional.FixedContinuationFiniteness.SelectedBalance, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.comparisonCost,
      `JainFirst.Unconditional.FixedContinuationFiniteness.SelectedBalance, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_energy_balance,
      `JainFirst.Unconditional.FixedContinuationFiniteness.SelectedBalance, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.autonomous_energy_balance,
      `JainFirst.Unconditional.FixedContinuationFiniteness.ZeroBalance, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.matched_area_from_indices,
      `JainFirst.Unconditional.FixedContinuationFiniteness.ChainArea, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.autonomous_relabel,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Autonomous, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.autonomous_reading,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Autonomous, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.central_reading,
      `JainFirst.Unconditional.FixedContinuationFiniteness.CentralReading, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.energy_of_tail,
      `JainFirst.Unconditional.FixedContinuationFiniteness.EndReading, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.same_profile,
      `JainFirst.Unconditional.FixedContinuationFiniteness.EndReading, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_band_limit,
      `JainFirst.Unconditional.FixedContinuationFiniteness.BandLimit, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.matched_level,
      `JainFirst.Unconditional.FixedContinuationFiniteness.ReadLevel, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.matched_energy_identity,
      `JainFirst.Unconditional.FixedContinuationFiniteness.EnergyIdentity, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.matched_sequence_constant,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Constant, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.finite_selected_comparison,
      `JainFirst.Unconditional.FixedContinuationFiniteness.MovingFinite, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.nextStart,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Pairs, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.nextStart_path,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Pairs, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.RigidPairs,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Pairs, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.finite_rigidPairs,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Pairs, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity.select_members_below_one,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Weight, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.LiteralSplice,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Literal, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.literalSplice_exists,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Literal, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.literalSplice_bound,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Row, "theorem"),
    (`JainFirst.Unconditional.FixedContinuationFiniteness.uniform_physical_bound,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Uniform, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SelectedSplices,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Composition, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedSplices_exist,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Composition, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.uniform_moving_composition,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Composition, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.literalSplice_admissible,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Application, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_moving_composition,
      `JainFirst.Unconditional.FixedContinuationFiniteness.Application, "theorem")]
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
    logInfo m!"MOVING_COMPOSITION_ERROR_AXIOMS {row.compress}"
  logInfo m!"MOVING_COMPOSITION_ERROR_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
