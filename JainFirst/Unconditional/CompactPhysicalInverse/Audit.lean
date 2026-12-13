module

public import JainFirst.Unconditional.CompactPhysicalInverse.Reference
import all JainFirst.Unconditional.CompactPhysicalInverse.Reference
public import JainFirst.Unconditional.CompactPhysicalInverse.Slice
import all JainFirst.Unconditional.CompactPhysicalInverse.Slice
public import JainFirst.Unconditional.CompactPhysicalInverse.Tube
import all JainFirst.Unconditional.CompactPhysicalInverse.Tube
public import JainFirst.Unconditional.CompactPhysicalInverse.Aligned
import all JainFirst.Unconditional.CompactPhysicalInverse.Aligned
public import JainFirst.Unconditional.CompactPhysicalInverse.Inverse
import all JainFirst.Unconditional.CompactPhysicalInverse.Inverse
public import JainFirst.Unconditional.CompactPhysicalInverse.Estimate
import all JainFirst.Unconditional.CompactPhysicalInverse.Estimate
public import JainFirst.Unconditional.CompactPhysicalInverse.Residual
import all JainFirst.Unconditional.CompactPhysicalInverse.Residual
import Lean

/-! Audit the sliced inverse on both ends with the original coupled Hamiltonian flow. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Unconditional.CompactPhysicalInverse.reference
#check @JainFirst.Unconditional.CompactPhysicalInverse.aligned_physical
#check @JainFirst.Unconditional.CompactPhysicalInverse.negative_centre
#check @JainFirst.Unconditional.CompactPhysicalInverse.negative_tube
#check @JainFirst.Unconditional.CompactPhysicalInverse.positive_centre
#check @JainFirst.Unconditional.CompactPhysicalInverse.positive_tube
#check @JainFirst.Unconditional.CompactPhysicalInverse.negative_aligned_phase
#check @JainFirst.Unconditional.CompactPhysicalInverse.positive_aligned_phase
#check @JainFirst.Unconditional.CompactPhysicalInverse.negative_inverse
#check @JainFirst.Unconditional.CompactPhysicalInverse.positive_inverse
#check @JainFirst.Unconditional.CompactPhysicalInverse.PhysicalEstimate
#check @JainFirst.Unconditional.CompactPhysicalInverse.physical_estimate
#check @JainFirst.Unconditional.CompactPhysicalInverse.physical_end
#check @JainFirst.Unconditional.CompactPhysicalInverse.physical_collars
#check @JainFirst.Unconditional.CompactPhysicalInverse.residual_physical_inverse

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.CompactPhysicalInverse.Reference,
    `JainFirst.Unconditional.CompactPhysicalInverse.Slice,
    `JainFirst.Unconditional.CompactPhysicalInverse.Tube,
    `JainFirst.Unconditional.CompactPhysicalInverse.Aligned,
    `JainFirst.Unconditional.CompactPhysicalInverse.Inverse,
    `JainFirst.Unconditional.CompactPhysicalInverse.Estimate,
    `JainFirst.Unconditional.CompactPhysicalInverse.Residual]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactPhysicalInverse.reference,
      `JainFirst.Unconditional.CompactPhysicalInverse.Reference, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.aligned_physical,
      `JainFirst.Unconditional.CompactPhysicalInverse.Slice, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.negative_centre,
      `JainFirst.Unconditional.CompactPhysicalInverse.Tube, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.negative_tube,
      `JainFirst.Unconditional.CompactPhysicalInverse.Tube, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.positive_centre,
      `JainFirst.Unconditional.CompactPhysicalInverse.Tube, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.positive_tube,
      `JainFirst.Unconditional.CompactPhysicalInverse.Tube, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.negative_aligned_phase,
      `JainFirst.Unconditional.CompactPhysicalInverse.Aligned, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.positive_aligned_phase,
      `JainFirst.Unconditional.CompactPhysicalInverse.Aligned, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.negative_inverse,
      `JainFirst.Unconditional.CompactPhysicalInverse.Inverse, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.positive_inverse,
      `JainFirst.Unconditional.CompactPhysicalInverse.Inverse, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.PhysicalEstimate,
      `JainFirst.Unconditional.CompactPhysicalInverse.Estimate, "definition"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.physical_estimate,
      `JainFirst.Unconditional.CompactPhysicalInverse.Estimate, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.physical_end,
      `JainFirst.Unconditional.CompactPhysicalInverse.Residual, "definition"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.physical_collars,
      `JainFirst.Unconditional.CompactPhysicalInverse.Residual, "theorem"),
    (`JainFirst.Unconditional.CompactPhysicalInverse.residual_physical_inverse,
      `JainFirst.Unconditional.CompactPhysicalInverse.Residual, "theorem")]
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
    logInfo m!"COMPACT_PHYSICAL_INVERSE_AXIOMS {row.compress}"
  logInfo m!"COMPACT_PHYSICAL_INVERSE_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
