module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Uniform
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Uniform
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Radial
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Radial
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Matrix
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Matrix
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Transfer
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Transfer
public import JainFirst.Unconditional.HomotopyFibreCoefficient.AllNecks
import all JainFirst.Unconditional.HomotopyFibreCoefficient.AllNecks
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Match
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Match
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Bound
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Bound
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Ambient
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Ambient
public import JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles
import all JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles
public import JainFirst.Unconditional.HomotopyFibreCoefficient.MovingReadout
import all JainFirst.Unconditional.HomotopyFibreCoefficient.MovingReadout
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Moving
import all JainFirst.Unconditional.HomotopyFibreCoefficient.Moving
import Lean

/-! Check all physical moving first-jet estimates, including local transport through the actual boundary shear. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.HomotopyFibreCoefficient.vertical
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.vertical_smooth
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_fibre
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.radial_mem
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.radial
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.radial_continuous
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.radial_apply
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_radial
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.matrix
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.weighted_formula
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_matrix
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.SameProfile
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.SameProfile.transition
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.Buffered
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.Buffered.shift
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.Represents
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.exists_representative
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.scale
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.vertical_eq_slice
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.matrix_eq_of_slice
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.fullMatrix
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.fullMatrix_sub_le
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.fullMatrix_formula
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.increment_mem
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_all_necks
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.translateSource
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.insertIncrement
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.smooth_translateSource
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.smooth_insertIncrement
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.transverse
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.offset
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.smooth_symbols
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.match_symbols
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.jetMatrix
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_symbols
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.ambient_eq
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.plus
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.minus
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.moving_clock
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.shifted_parameter
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.SameProfile.perturbation
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.moving_hamiltonian
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.movingTime
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.smooth_movingTime
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.moving_readout_germ
#check @JainFirst.Unconditional.HomotopyFibreCoefficient.moving_fibre_coefficient

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Uniform,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Radial,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Matrix,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Transfer,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.AllNecks,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Match,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Bound,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Ambient,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingReadout,
    `JainFirst.Unconditional.HomotopyFibreCoefficient.Moving]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.vertical,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Uniform, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.vertical_smooth,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Uniform, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_fibre,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Uniform, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.radial_mem,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Uniform, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.radial,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Radial, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.radial_continuous,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Radial, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.radial_apply,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Radial, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_radial,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Radial, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.matrix,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Matrix, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.weighted_formula,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Matrix, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_matrix,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Matrix, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.SameProfile,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.SameProfile.transition,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.Buffered,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.Buffered.shift,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.Represents,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.exists_representative,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.scale,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.vertical_eq_slice,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Transfer, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.matrix_eq_of_slice,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Transfer, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.fullMatrix,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Transfer, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.fullMatrix_sub_le,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Transfer, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.fullMatrix_formula,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Transfer, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.increment_mem,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.AllNecks, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_all_necks,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.AllNecks, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.translateSource,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.insertIncrement,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.smooth_translateSource,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.smooth_insertIncrement,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.transverse,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.offset,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.smooth_symbols,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Symbols, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.match_symbols,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Match, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.jetMatrix,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Bound, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.uniform_symbols,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Bound, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.ambient_eq,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Ambient, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.plus,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.minus,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.moving_clock,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.shifted_parameter,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.SameProfile.perturbation,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.Represents.moving_hamiltonian,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingProfiles, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.movingTime,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingReadout, "definition"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.smooth_movingTime,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingReadout, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.moving_readout_germ,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.MovingReadout, "theorem"),
    (`JainFirst.Unconditional.HomotopyFibreCoefficient.moving_fibre_coefficient,
      `JainFirst.Unconditional.HomotopyFibreCoefficient.Moving, "theorem")]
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
    logInfo m!"MOVING_FIBRE_COEFFICIENT_AXIOMS {row.compress}"
  logInfo m!"MOVING_FIBRE_COEFFICIENT_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
