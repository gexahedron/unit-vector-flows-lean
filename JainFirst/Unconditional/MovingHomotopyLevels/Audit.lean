module

public import JainFirst.Unconditional.MovingHomotopyLevels.Centres
import all JainFirst.Unconditional.MovingHomotopyLevels.Centres
public import JainFirst.Unconditional.MovingHomotopyLevels.Maximal
import all JainFirst.Unconditional.MovingHomotopyLevels.Maximal
public import JainFirst.Unconditional.MovingHomotopyLevels.Budget
import all JainFirst.Unconditional.MovingHomotopyLevels.Budget
public import JainFirst.Unconditional.MovingHomotopyLevels.Ordered
import all JainFirst.Unconditional.MovingHomotopyLevels.Ordered
public import JainFirst.Unconditional.MovingHomotopyLevels.Values
import all JainFirst.Unconditional.MovingHomotopyLevels.Values
public import JainFirst.Unconditional.MovingHomotopyLevels.Window
import all JainFirst.Unconditional.MovingHomotopyLevels.Window
public import JainFirst.Unconditional.MovingHomotopyLevels.Lift
import all JainFirst.Unconditional.MovingHomotopyLevels.Lift
public import JainFirst.Unconditional.MovingHomotopyLevels.Gradient
import all JainFirst.Unconditional.MovingHomotopyLevels.Gradient
public import JainFirst.Unconditional.MovingHomotopyLevels.Upgrade
import all JainFirst.Unconditional.MovingHomotopyLevels.Upgrade
public import JainFirst.Unconditional.MovingHomotopyLevels.Readback
import all JainFirst.Unconditional.MovingHomotopyLevels.Readback
public import JainFirst.Unconditional.MovingHomotopyLevels.Physical
import all JainFirst.Unconditional.MovingHomotopyLevels.Physical
public import JainFirst.Unconditional.MovingHomotopyLevels.Profile
import all JainFirst.Unconditional.MovingHomotopyLevels.Profile
public import JainFirst.Unconditional.MovingHomotopyLevels.Mass
import all JainFirst.Unconditional.MovingHomotopyLevels.Mass
public import JainFirst.Unconditional.MovingHomotopyLevels.Passage
import all JainFirst.Unconditional.MovingHomotopyLevels.Passage
public import JainFirst.Unconditional.MovingHomotopyLevels.Charge
import all JainFirst.Unconditional.MovingHomotopyLevels.Charge
public import JainFirst.Unconditional.MovingHomotopyLevels.Energy
import all JainFirst.Unconditional.MovingHomotopyLevels.Energy
public import JainFirst.Unconditional.MovingHomotopyLevels.Horizontal
import all JainFirst.Unconditional.MovingHomotopyLevels.Horizontal
public import JainFirst.Unconditional.MovingHomotopyLevels.Gap
import all JainFirst.Unconditional.MovingHomotopyLevels.Gap
public import JainFirst.Unconditional.MovingHomotopyLevels.Levels
import all JainFirst.Unconditional.MovingHomotopyLevels.Levels
public import JainFirst.Unconditional.MovingHomotopyLevels.Native
import all JainFirst.Unconditional.MovingHomotopyLevels.Native
public import JainFirst.Unconditional.MovingHomotopyLevels.Region
import all JainFirst.Unconditional.MovingHomotopyLevels.Region
public import JainFirst.Unconditional.MovingHomotopyLevels.SelectedGap
import all JainFirst.Unconditional.MovingHomotopyLevels.SelectedGap
public import JainFirst.Unconditional.MovingHomotopyLevels.Prescribed
import all JainFirst.Unconditional.MovingHomotopyLevels.Prescribed
public import JainFirst.Unconditional.MovingHomotopyLevels.Escape
import all JainFirst.Unconditional.MovingHomotopyLevels.Escape
public import JainFirst.Unconditional.MovingHomotopyLevels.Uniform
import all JainFirst.Unconditional.MovingHomotopyLevels.Uniform
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph
import all JainFirst.Unconditional.MovingHomotopyLevels.Graph
public import JainFirst.Unconditional.MovingHomotopyLevels.Footprint
import all JainFirst.Unconditional.MovingHomotopyLevels.Footprint
import Lean

/-! Audit every implementation declaration in the moving homotopy extraction. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.MovingHomotopyLevels.Far
#check @JainFirst.Unconditional.MovingHomotopyLevels.Extra
#check @JainFirst.Unconditional.MovingHomotopyLevels.Extra.all
#check @JainFirst.Unconditional.MovingHomotopyLevels.Extra.separated
#check @JainFirst.Unconditional.MovingHomotopyLevels.Extra.extend
#check @JainFirst.Unconditional.MovingHomotopyLevels.Exhausts
#check @JainFirst.Unconditional.MovingHomotopyLevels.maximal
#check @JainFirst.Unconditional.MovingHomotopyLevels.Pays
#check @JainFirst.Unconditional.MovingHomotopyLevels.Pays.keep
#check @JainFirst.Unconditional.MovingHomotopyLevels.Extra.budget
#check @JainFirst.Unconditional.MovingHomotopyLevels.Ordered
#check @JainFirst.Unconditional.MovingHomotopyLevels.ordered
#check @JainFirst.Unconditional.MovingHomotopyLevels.Concentrates
#check @JainFirst.Unconditional.MovingHomotopyLevels.recentered
#check @JainFirst.Unconditional.MovingHomotopyLevels.native_values
#check @JainFirst.Unconditional.MovingHomotopyLevels.family_window_jets
#check @JainFirst.Unconditional.MovingHomotopyLevels.straight
#check @JainFirst.Unconditional.MovingHomotopyLevels.undo
#check @JainFirst.Unconditional.MovingHomotopyLevels.undo_smooth
#check @JainFirst.Unconditional.MovingHomotopyLevels.undo_straight
#check @JainFirst.Unconditional.MovingHomotopyLevels.straight_smooth
#check @JainFirst.Unconditional.MovingHomotopyLevels.straight_equation
#check @JainFirst.Unconditional.MovingHomotopyLevels.straight_values
#check @JainFirst.Unconditional.MovingHomotopyLevels.ambientStraight
#check @JainFirst.Unconditional.MovingHomotopyLevels.ambientStraight_smooth
#check @JainFirst.Unconditional.MovingHomotopyLevels.ambientStraight_eq
#check @JainFirst.Unconditional.MovingHomotopyLevels.straight_gradient
#check @JainFirst.Unconditional.MovingHomotopyLevels.straight_jets
#check @JainFirst.Unconditional.MovingHomotopyLevels.ungauged_jets
#check @JainFirst.Unconditional.MovingHomotopyLevels.moving_limit
#check @JainFirst.Unconditional.MovingHomotopyLevels.maps
#check @JainFirst.Unconditional.MovingHomotopyLevels.Profile
#check @JainFirst.Unconditional.MovingHomotopyLevels.Profile.keep
#check @JainFirst.Unconditional.MovingHomotopyLevels.on_window
#check @JainFirst.Unconditional.MovingHomotopyLevels.window_mass
#check @JainFirst.Unconditional.MovingHomotopyLevels.Reading
#check @JainFirst.Unconditional.MovingHomotopyLevels.Reading.keep
#check @JainFirst.Unconditional.MovingHomotopyLevels.passage
#check @JainFirst.Unconditional.MovingHomotopyLevels.shifted_finite
#check @JainFirst.Unconditional.MovingHomotopyLevels.pay_concentration
#check @JainFirst.Unconditional.MovingHomotopyLevels.pay_energy
#check @JainFirst.Unconditional.MovingHomotopyLevels.disc
#check @JainFirst.Unconditional.MovingHomotopyLevels.mass
#check @JainFirst.Unconditional.MovingHomotopyLevels.disc_compact
#check @JainFirst.Unconditional.MovingHomotopyLevels.disc_strip
#check @JainFirst.Unconditional.MovingHomotopyLevels.unpunctured_energy
#check @JainFirst.Unconditional.MovingHomotopyLevels.horizontal_window
#check @JainFirst.Unconditional.MovingHomotopyLevels.horizontal_finite
#check @JainFirst.Unconditional.MovingHomotopyLevels.LimitGap
#check @JainFirst.Unconditional.MovingHomotopyLevels.autonomous_pay
#check @JainFirst.Unconditional.MovingHomotopyLevels.AutonomousAt
#check @JainFirst.Unconditional.MovingHomotopyLevels.AutonomousAt.keep
#check @JainFirst.Unconditional.MovingHomotopyLevels.Auxiliary
#check @JainFirst.Unconditional.MovingHomotopyLevels.Auxiliary.keep
#check @JainFirst.Unconditional.MovingHomotopyLevels.Levels
#check @JainFirst.Unconditional.MovingHomotopyLevels.assemble
#check @JainFirst.Unconditional.MovingHomotopyLevels.AutonomousAt.reading
#check @JainFirst.Unconditional.MovingHomotopyLevels.native_levels
#check @JainFirst.Unconditional.MovingHomotopyLevels.transition
#check @JainFirst.Unconditional.MovingHomotopyLevels.transitions_separated
#check @JainFirst.Unconditional.MovingHomotopyLevels.Region
#check @JainFirst.Unconditional.MovingHomotopyLevels.Selects
#check @JainFirst.Unconditional.MovingHomotopyLevels.selects_finite
#check @JainFirst.Unconditional.MovingHomotopyLevels.selects_transitions
#check @JainFirst.Unconditional.MovingHomotopyLevels.vertical
#check @JainFirst.Unconditional.MovingHomotopyLevels.selected_gap
#check @JainFirst.Unconditional.MovingHomotopyLevels.finite_reading
#check @JainFirst.Unconditional.MovingHomotopyLevels.first_reading
#check @JainFirst.Unconditional.MovingHomotopyLevels.second_reading
#check @JainFirst.Unconditional.MovingHomotopyLevels.lower_endpoint
#check @JainFirst.Unconditional.MovingHomotopyLevels.autonomous_reading
#check @JainFirst.Unconditional.MovingHomotopyLevels.UniformLevels
#check @JainFirst.Unconditional.MovingHomotopyLevels.uniform_levels
#check @JainFirst.Unconditional.MovingHomotopyLevels.selected_moving_levels
#check @JainFirst.Unconditional.MovingHomotopyLevels.disc_shift
#check @JainFirst.Unconditional.MovingHomotopyLevels.mass_original

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.MovingHomotopyLevels.Centres,
    `JainFirst.Unconditional.MovingHomotopyLevels.Maximal,
    `JainFirst.Unconditional.MovingHomotopyLevels.Budget,
    `JainFirst.Unconditional.MovingHomotopyLevels.Ordered,
    `JainFirst.Unconditional.MovingHomotopyLevels.Values,
    `JainFirst.Unconditional.MovingHomotopyLevels.Window,
    `JainFirst.Unconditional.MovingHomotopyLevels.Lift,
    `JainFirst.Unconditional.MovingHomotopyLevels.Gradient,
    `JainFirst.Unconditional.MovingHomotopyLevels.Upgrade,
    `JainFirst.Unconditional.MovingHomotopyLevels.Readback,
    `JainFirst.Unconditional.MovingHomotopyLevels.Physical,
    `JainFirst.Unconditional.MovingHomotopyLevels.Profile,
    `JainFirst.Unconditional.MovingHomotopyLevels.Mass,
    `JainFirst.Unconditional.MovingHomotopyLevels.Passage,
    `JainFirst.Unconditional.MovingHomotopyLevels.Charge,
    `JainFirst.Unconditional.MovingHomotopyLevels.Energy,
    `JainFirst.Unconditional.MovingHomotopyLevels.Horizontal,
    `JainFirst.Unconditional.MovingHomotopyLevels.Gap,
    `JainFirst.Unconditional.MovingHomotopyLevels.Levels,
    `JainFirst.Unconditional.MovingHomotopyLevels.Native,
    `JainFirst.Unconditional.MovingHomotopyLevels.Region,
    `JainFirst.Unconditional.MovingHomotopyLevels.SelectedGap,
    `JainFirst.Unconditional.MovingHomotopyLevels.Prescribed,
    `JainFirst.Unconditional.MovingHomotopyLevels.Escape,
    `JainFirst.Unconditional.MovingHomotopyLevels.Uniform,
    `JainFirst.Unconditional.MovingHomotopyLevels.Graph,
    `JainFirst.Unconditional.MovingHomotopyLevels.Footprint]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.MovingHomotopyLevels.Far,
      `JainFirst.Unconditional.MovingHomotopyLevels.Centres, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Extra,
      `JainFirst.Unconditional.MovingHomotopyLevels.Centres, "inductive"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Extra.all,
      `JainFirst.Unconditional.MovingHomotopyLevels.Centres, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Extra.separated,
      `JainFirst.Unconditional.MovingHomotopyLevels.Centres, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Extra.extend,
      `JainFirst.Unconditional.MovingHomotopyLevels.Centres, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Exhausts,
      `JainFirst.Unconditional.MovingHomotopyLevels.Maximal, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.maximal,
      `JainFirst.Unconditional.MovingHomotopyLevels.Maximal, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Pays,
      `JainFirst.Unconditional.MovingHomotopyLevels.Budget, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Pays.keep,
      `JainFirst.Unconditional.MovingHomotopyLevels.Budget, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Extra.budget,
      `JainFirst.Unconditional.MovingHomotopyLevels.Budget, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Ordered,
      `JainFirst.Unconditional.MovingHomotopyLevels.Ordered, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.ordered,
      `JainFirst.Unconditional.MovingHomotopyLevels.Ordered, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Concentrates,
      `JainFirst.Unconditional.MovingHomotopyLevels.Values, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.recentered,
      `JainFirst.Unconditional.MovingHomotopyLevels.Values, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.native_values,
      `JainFirst.Unconditional.MovingHomotopyLevels.Values, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.family_window_jets,
      `JainFirst.Unconditional.MovingHomotopyLevels.Window, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.straight,
      `JainFirst.Unconditional.MovingHomotopyLevels.Lift, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.undo,
      `JainFirst.Unconditional.MovingHomotopyLevels.Lift, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.undo_smooth,
      `JainFirst.Unconditional.MovingHomotopyLevels.Lift, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.undo_straight,
      `JainFirst.Unconditional.MovingHomotopyLevels.Lift, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.straight_smooth,
      `JainFirst.Unconditional.MovingHomotopyLevels.Lift, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.straight_equation,
      `JainFirst.Unconditional.MovingHomotopyLevels.Lift, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.straight_values,
      `JainFirst.Unconditional.MovingHomotopyLevels.Lift, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.ambientStraight,
      `JainFirst.Unconditional.MovingHomotopyLevels.Gradient, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.ambientStraight_smooth,
      `JainFirst.Unconditional.MovingHomotopyLevels.Gradient, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.ambientStraight_eq,
      `JainFirst.Unconditional.MovingHomotopyLevels.Gradient, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.straight_gradient,
      `JainFirst.Unconditional.MovingHomotopyLevels.Gradient, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.straight_jets,
      `JainFirst.Unconditional.MovingHomotopyLevels.Upgrade, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.ungauged_jets,
      `JainFirst.Unconditional.MovingHomotopyLevels.Readback, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.moving_limit,
      `JainFirst.Unconditional.MovingHomotopyLevels.Physical, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.maps,
      `JainFirst.Unconditional.MovingHomotopyLevels.Profile, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Profile,
      `JainFirst.Unconditional.MovingHomotopyLevels.Profile, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Profile.keep,
      `JainFirst.Unconditional.MovingHomotopyLevels.Profile, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.on_window,
      `JainFirst.Unconditional.MovingHomotopyLevels.Mass, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.window_mass,
      `JainFirst.Unconditional.MovingHomotopyLevels.Mass, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Reading,
      `JainFirst.Unconditional.MovingHomotopyLevels.Passage, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Reading.keep,
      `JainFirst.Unconditional.MovingHomotopyLevels.Passage, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.passage,
      `JainFirst.Unconditional.MovingHomotopyLevels.Passage, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.shifted_finite,
      `JainFirst.Unconditional.MovingHomotopyLevels.Charge, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.pay_concentration,
      `JainFirst.Unconditional.MovingHomotopyLevels.Charge, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.pay_energy,
      `JainFirst.Unconditional.MovingHomotopyLevels.Charge, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.disc,
      `JainFirst.Unconditional.MovingHomotopyLevels.Energy, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.mass,
      `JainFirst.Unconditional.MovingHomotopyLevels.Energy, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.disc_compact,
      `JainFirst.Unconditional.MovingHomotopyLevels.Energy, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.disc_strip,
      `JainFirst.Unconditional.MovingHomotopyLevels.Energy, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.unpunctured_energy,
      `JainFirst.Unconditional.MovingHomotopyLevels.Energy, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.horizontal_window,
      `JainFirst.Unconditional.MovingHomotopyLevels.Horizontal, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.horizontal_finite,
      `JainFirst.Unconditional.MovingHomotopyLevels.Horizontal, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.LimitGap,
      `JainFirst.Unconditional.MovingHomotopyLevels.Gap, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.autonomous_pay,
      `JainFirst.Unconditional.MovingHomotopyLevels.Gap, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.AutonomousAt,
      `JainFirst.Unconditional.MovingHomotopyLevels.Levels, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.AutonomousAt.keep,
      `JainFirst.Unconditional.MovingHomotopyLevels.Levels, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Auxiliary,
      `JainFirst.Unconditional.MovingHomotopyLevels.Levels, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Auxiliary.keep,
      `JainFirst.Unconditional.MovingHomotopyLevels.Levels, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Levels,
      `JainFirst.Unconditional.MovingHomotopyLevels.Levels, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.assemble,
      `JainFirst.Unconditional.MovingHomotopyLevels.Levels, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.AutonomousAt.reading,
      `JainFirst.Unconditional.MovingHomotopyLevels.Native, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.native_levels,
      `JainFirst.Unconditional.MovingHomotopyLevels.Native, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.transition,
      `JainFirst.Unconditional.MovingHomotopyLevels.Region, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.transitions_separated,
      `JainFirst.Unconditional.MovingHomotopyLevels.Region, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Region,
      `JainFirst.Unconditional.MovingHomotopyLevels.Region, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.Selects,
      `JainFirst.Unconditional.MovingHomotopyLevels.Region, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.selects_finite,
      `JainFirst.Unconditional.MovingHomotopyLevels.Region, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.selects_transitions,
      `JainFirst.Unconditional.MovingHomotopyLevels.Region, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.vertical,
      `JainFirst.Unconditional.MovingHomotopyLevels.SelectedGap, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.selected_gap,
      `JainFirst.Unconditional.MovingHomotopyLevels.SelectedGap, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.finite_reading,
      `JainFirst.Unconditional.MovingHomotopyLevels.Prescribed, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.first_reading,
      `JainFirst.Unconditional.MovingHomotopyLevels.Prescribed, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.second_reading,
      `JainFirst.Unconditional.MovingHomotopyLevels.Prescribed, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.lower_endpoint,
      `JainFirst.Unconditional.MovingHomotopyLevels.Escape, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.autonomous_reading,
      `JainFirst.Unconditional.MovingHomotopyLevels.Escape, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.UniformLevels,
      `JainFirst.Unconditional.MovingHomotopyLevels.Uniform, "definition"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.uniform_levels,
      `JainFirst.Unconditional.MovingHomotopyLevels.Uniform, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.selected_moving_levels,
      `JainFirst.Unconditional.MovingHomotopyLevels.Graph, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.disc_shift,
      `JainFirst.Unconditional.MovingHomotopyLevels.Footprint, "theorem"),
    (`JainFirst.Unconditional.MovingHomotopyLevels.mass_original,
      `JainFirst.Unconditional.MovingHomotopyLevels.Footprint, "theorem")]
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
    logInfo m!"MOVING_HOMOTOPY_LEVELS_AXIOMS {row.compress}"
  logInfo m!"MOVING_HOMOTOPY_LEVELS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
