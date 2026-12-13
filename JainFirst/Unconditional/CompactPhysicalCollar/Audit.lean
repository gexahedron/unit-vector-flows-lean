module

public import JainFirst.Unconditional.CompactPhysicalCollar.Raw
import all JainFirst.Unconditional.CompactPhysicalCollar.Raw
public import JainFirst.Unconditional.CompactPhysicalCollar.Joint
import all JainFirst.Unconditional.CompactPhysicalCollar.Joint
public import JainFirst.Unconditional.CompactPhysicalCollar.Exterior
import all JainFirst.Unconditional.CompactPhysicalCollar.Exterior
public import JainFirst.Unconditional.CompactPhysicalCollar.Window
import all JainFirst.Unconditional.CompactPhysicalCollar.Window
public import JainFirst.Unconditional.CompactPhysicalCollar.Signs
import all JainFirst.Unconditional.CompactPhysicalCollar.Signs
public import JainFirst.Unconditional.CompactPhysicalCollar.Sides
import all JainFirst.Unconditional.CompactPhysicalCollar.Sides
public import JainFirst.Unconditional.CompactPhysicalCollar.Jets
import all JainFirst.Unconditional.CompactPhysicalCollar.Jets
public import JainFirst.Unconditional.CompactPhysicalCollar.Both
import all JainFirst.Unconditional.CompactPhysicalCollar.Both
public import JainFirst.Unconditional.CompactPhysicalCollar.Control
import all JainFirst.Unconditional.CompactPhysicalCollar.Control
public import JainFirst.Unconditional.CompactPhysicalCollar.Collar
import all JainFirst.Unconditional.CompactPhysicalCollar.Collar
public import JainFirst.Unconditional.CompactPhysicalCollar.Gauges
import all JainFirst.Unconditional.CompactPhysicalCollar.Gauges
public import JainFirst.Unconditional.CompactPhysicalCollar.Shift
import all JainFirst.Unconditional.CompactPhysicalCollar.Shift
public import JainFirst.Unconditional.CompactPhysicalCollar.Negative
import all JainFirst.Unconditional.CompactPhysicalCollar.Negative
public import JainFirst.Unconditional.CompactPhysicalCollar.Positive
import all JainFirst.Unconditional.CompactPhysicalCollar.Positive
public import JainFirst.Unconditional.CompactPhysicalCollar.OfSets
import all JainFirst.Unconditional.CompactPhysicalCollar.OfSets
public import JainFirst.Unconditional.CompactPhysicalCollar.Branes
import all JainFirst.Unconditional.CompactPhysicalCollar.Branes
public import JainFirst.Unconditional.CompactPhysicalCollar.Family
import all JainFirst.Unconditional.CompactPhysicalCollar.Family
import Lean

/-! Audit the coupled compact continuation collars and the original source gauges on both signs. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactPhysicalCollar.rawAt
#check @JainFirst.Unconditional.CompactPhysicalCollar.matrixAt
#check @JainFirst.Unconditional.CompactPhysicalCollar.physical_matrix
#check @JainFirst.Unconditional.CompactPhysicalCollar.validInput
#check @JainFirst.Unconditional.CompactPhysicalCollar.joint
#check @JainFirst.Unconditional.CompactPhysicalCollar.joint_smooth
#check @JainFirst.Unconditional.CompactPhysicalCollar.joint_eq
#check @JainFirst.Unconditional.CompactPhysicalCollar.exterior
#check @JainFirst.Unconditional.CompactPhysicalCollar.exterior_smooth
#check @JainFirst.Unconditional.CompactPhysicalCollar.exterior_position
#check @JainFirst.Unconditional.CompactPhysicalCollar.exterior_eq
#check @JainFirst.Unconditional.CompactPhysicalCollar.eventually_valid
#check @JainFirst.Unconditional.CompactPhysicalCollar.negative_valid
#check @JainFirst.Unconditional.CompactPhysicalCollar.positive_valid
#check @JainFirst.Unconditional.CompactPhysicalCollar.left_exterior
#check @JainFirst.Unconditional.CompactPhysicalCollar.right_exterior
#check @JainFirst.Unconditional.CompactPhysicalCollar.endJet
#check @JainFirst.Unconditional.CompactPhysicalCollar.fixed_jet
#check @JainFirst.Unconditional.CompactPhysicalCollar.shifted_jet
#check @JainFirst.Unconditional.CompactPhysicalCollar.feature_control
#check @JainFirst.Unconditional.CompactPhysicalCollar.negative_control
#check @JainFirst.Unconditional.CompactPhysicalCollar.positive_control
#check @JainFirst.Unconditional.CompactPhysicalCollar.NegativeCollar
#check @JainFirst.Unconditional.CompactPhysicalCollar.PositiveCollar
#check @JainFirst.Unconditional.CompactPhysicalCollar.negative_continuous
#check @JainFirst.Unconditional.CompactPhysicalCollar.positive_continuous
#check @JainFirst.Unconditional.CompactPhysicalCollar.shifted_frames
#check @JainFirst.Unconditional.CompactPhysicalCollar.negative_frames
#check @JainFirst.Unconditional.CompactPhysicalCollar.positive_frames
#check @JainFirst.Unconditional.CompactPhysicalCollar.negative_ofSets
#check @JainFirst.Unconditional.CompactPhysicalCollar.positive_ofSets
#check @JainFirst.Unconditional.CompactPhysicalCollar.negative_branes
#check @JainFirst.Unconditional.CompactPhysicalCollar.positive_branes
#check @JainFirst.Unconditional.CompactPhysicalCollar.ContinuousCollars
#check @JainFirst.Unconditional.CompactPhysicalCollar.continuous_physical_collars

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactPhysicalCollar.Raw,
    `JainFirst.Unconditional.CompactPhysicalCollar.Joint,
    `JainFirst.Unconditional.CompactPhysicalCollar.Exterior,
    `JainFirst.Unconditional.CompactPhysicalCollar.Window,
    `JainFirst.Unconditional.CompactPhysicalCollar.Signs,
    `JainFirst.Unconditional.CompactPhysicalCollar.Sides,
    `JainFirst.Unconditional.CompactPhysicalCollar.Jets,
    `JainFirst.Unconditional.CompactPhysicalCollar.Both,
    `JainFirst.Unconditional.CompactPhysicalCollar.Control,
    `JainFirst.Unconditional.CompactPhysicalCollar.Collar,
    `JainFirst.Unconditional.CompactPhysicalCollar.Gauges,
    `JainFirst.Unconditional.CompactPhysicalCollar.Shift,
    `JainFirst.Unconditional.CompactPhysicalCollar.Negative,
    `JainFirst.Unconditional.CompactPhysicalCollar.Positive,
    `JainFirst.Unconditional.CompactPhysicalCollar.OfSets,
    `JainFirst.Unconditional.CompactPhysicalCollar.Branes,
    `JainFirst.Unconditional.CompactPhysicalCollar.Family]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactPhysicalCollar.rawAt,
      `JainFirst.Unconditional.CompactPhysicalCollar.Raw, "definition"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.matrixAt,
      `JainFirst.Unconditional.CompactPhysicalCollar.Raw, "definition"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.physical_matrix,
      `JainFirst.Unconditional.CompactPhysicalCollar.Raw, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.validInput,
      `JainFirst.Unconditional.CompactPhysicalCollar.Joint, "definition"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.joint,
      `JainFirst.Unconditional.CompactPhysicalCollar.Joint, "definition"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.joint_smooth,
      `JainFirst.Unconditional.CompactPhysicalCollar.Joint, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.joint_eq,
      `JainFirst.Unconditional.CompactPhysicalCollar.Joint, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.exterior,
      `JainFirst.Unconditional.CompactPhysicalCollar.Exterior, "definition"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.exterior_smooth,
      `JainFirst.Unconditional.CompactPhysicalCollar.Exterior, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.exterior_position,
      `JainFirst.Unconditional.CompactPhysicalCollar.Exterior, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.exterior_eq,
      `JainFirst.Unconditional.CompactPhysicalCollar.Exterior, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.eventually_valid,
      `JainFirst.Unconditional.CompactPhysicalCollar.Window, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.negative_valid,
      `JainFirst.Unconditional.CompactPhysicalCollar.Signs, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.positive_valid,
      `JainFirst.Unconditional.CompactPhysicalCollar.Signs, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.left_exterior,
      `JainFirst.Unconditional.CompactPhysicalCollar.Sides, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.right_exterior,
      `JainFirst.Unconditional.CompactPhysicalCollar.Sides, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.endJet,
      `JainFirst.Unconditional.CompactPhysicalCollar.Jets, "definition"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.fixed_jet,
      `JainFirst.Unconditional.CompactPhysicalCollar.Jets, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.shifted_jet,
      `JainFirst.Unconditional.CompactPhysicalCollar.Jets, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.feature_control,
      `JainFirst.Unconditional.CompactPhysicalCollar.Both, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.negative_control,
      `JainFirst.Unconditional.CompactPhysicalCollar.Control, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.positive_control,
      `JainFirst.Unconditional.CompactPhysicalCollar.Control, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.NegativeCollar,
      `JainFirst.Unconditional.CompactPhysicalCollar.Collar, "inductive"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.PositiveCollar,
      `JainFirst.Unconditional.CompactPhysicalCollar.Collar, "inductive"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.negative_continuous,
      `JainFirst.Unconditional.CompactPhysicalCollar.Gauges, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.positive_continuous,
      `JainFirst.Unconditional.CompactPhysicalCollar.Gauges, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.shifted_frames,
      `JainFirst.Unconditional.CompactPhysicalCollar.Shift, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.negative_frames,
      `JainFirst.Unconditional.CompactPhysicalCollar.Negative, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.positive_frames,
      `JainFirst.Unconditional.CompactPhysicalCollar.Positive, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.negative_ofSets,
      `JainFirst.Unconditional.CompactPhysicalCollar.OfSets, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.positive_ofSets,
      `JainFirst.Unconditional.CompactPhysicalCollar.OfSets, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.negative_branes,
      `JainFirst.Unconditional.CompactPhysicalCollar.Branes, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.positive_branes,
      `JainFirst.Unconditional.CompactPhysicalCollar.Branes, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.ContinuousCollars,
      `JainFirst.Unconditional.CompactPhysicalCollar.Family, "definition"),
    (`JainFirst.Unconditional.CompactPhysicalCollar.continuous_physical_collars,
      `JainFirst.Unconditional.CompactPhysicalCollar.Family, "theorem")]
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
    logInfo m!"COMPACT_PHYSICAL_COLLAR_AXIOMS {row.compress}"
  logInfo m!"COMPACT_PHYSICAL_COLLAR_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
