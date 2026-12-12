module

public import JainFirst.Validation.Outgoing351FinalFrameBridge
import all JainFirst.Validation.Outgoing351FinalFrameBridge
public import JainFirst.Validation.Outgoing351HeldFinalCharacterBridge
import all JainFirst.Validation.Outgoing351HeldFinalCharacterBridge
import Lean

/-! Audit the two original outgoing #351 bridges without importing #353.
Record every compiled declaration originating in those bridges, including
private and generated declarations, and check the original public contracts. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

#check @JainFirst.Floer.V4.OtherFinalFrame.hybrid
#check @JainFirst.Floer.V4.OtherFinalFrame.hybrid_flow
#check @JainFirst.Floer.V4.OtherFinalFrame.transportedHamiltonian
#check @JainFirst.Floer.V4.OtherFinalFrame.contMDiff_transportedHamiltonian
#check @JainFirst.Floer.V4.OtherFinalFrame.after
#check @JainFirst.Floer.V4.OtherFinalFrame.residual_covariance
#check @JainFirst.Floer.V4.OtherFinalFrame.curve_defect_covariance
#check @JainFirst.Pairwise.GraphCoefficients.heldFinalMapDegreeDifference
#check @JainFirst.Pairwise.GraphCoefficients.exists_heldFinalMap_endpoint_gauge_otherPhysical

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[`JainFirst.Validation.Outgoing351FinalFrameBridge, `JainFirst.Validation.Outgoing351HeldFinalCharacterBridge]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Floer.V4.OtherFinalFrame.hybrid,
      `JainFirst.Validation.Outgoing351FinalFrameBridge, "definition"),
    (`JainFirst.Floer.V4.OtherFinalFrame.hybrid_flow,
      `JainFirst.Validation.Outgoing351FinalFrameBridge, "theorem"),
    (`JainFirst.Floer.V4.OtherFinalFrame.transportedHamiltonian,
      `JainFirst.Validation.Outgoing351FinalFrameBridge, "definition"),
    (`JainFirst.Floer.V4.OtherFinalFrame.contMDiff_transportedHamiltonian,
      `JainFirst.Validation.Outgoing351FinalFrameBridge, "theorem"),
    (`JainFirst.Floer.V4.OtherFinalFrame.after,
      `JainFirst.Validation.Outgoing351FinalFrameBridge, "definition"),
    (`JainFirst.Floer.V4.OtherFinalFrame.residual_covariance,
      `JainFirst.Validation.Outgoing351FinalFrameBridge, "theorem"),
    (`JainFirst.Floer.V4.OtherFinalFrame.curve_defect_covariance,
      `JainFirst.Validation.Outgoing351FinalFrameBridge, "theorem"),
    (`JainFirst.Pairwise.GraphCoefficients.heldFinalMapDegreeDifference,
      `JainFirst.Validation.Outgoing351HeldFinalCharacterBridge, "definition"),
    (`JainFirst.Pairwise.GraphCoefficients.exists_heldFinalMap_endpoint_gauge_otherPhysical,
      `JainFirst.Validation.Outgoing351HeldFinalCharacterBridge, "theorem")]
  let contracts : Array Name := #[
    `JainFirst.Floer.V4.OtherFinalFrame.residual_covariance,
    `JainFirst.Floer.V4.OtherFinalFrame.curve_defect_covariance,
    `JainFirst.Pairwise.GraphCoefficients.exists_heldFinalMap_endpoint_gauge_otherPhysical]
  let defCount := (required.filter (fun q ↦ q.2.2 == "definition")).size
  let thmCount := (required.filter (fun q ↦ q.2.2 == "theorem")).size
  unless owners.size == 2 && required.size == 9 && defCount == 4 && thmCount == 5 &&
      contracts.size == 3 do
    throwError "Wrong authored inventory for the two outgoing #351 bridges"
  for owner in owners do
    unless full.header.moduleNames.contains owner &&
        (env.imports.any fun i ↦ i.module == owner && i.isExported) &&
        (env.imports.any fun i ↦ i.module == owner && i.importAll) do
      throwError m!"Missing direct public or import-all view of {owner}"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let originOf (name : Name) : Option Name :=
    (full.getModuleIdxFor? name).map (fun idx ↦ full.header.moduleNames[idx.toNat]!)
  let mut seen : Array Name := #[]
  for (name, owner, kind) in required do
    let some info := full.find? name
      | throwError m!"Missing #351 bridge declaration: {name}"
    unless originOf name == some owner && exported.contains name && !isPrivateName name &&
        !seen.contains name && kindOf info == kind do
      throwError m!"Wrong origin, visibility, kind or duplicate #351 bridge head: {name}"
    seen := seen.push name
    if contracts.contains name then
      let rendered ← liftTermElabM do
        withOptions (fun o ↦ ((o.setBool `pp.deepTerms true).setBool
          `pp.funBinderTypes true).set `pp.maxSteps (1000000 : Nat)) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if rendered.contains '⋯' then
        throwError m!"Incomplete #351 bridge type printout: {name}"
      logInfo m!"OUTGOING_351_BRIDGES_CONTRACT {name} {rendered}"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match originOf name with
    | some owner => if owners.contains owner then acc.push name else acc
    | none => acc).qsort Name.quickLt
  unless seen.all (fun name ↦ names.contains name) &&
      contracts.all (fun name ↦ seen.contains name) do
    throwError "A required #351 bridge head escaped the exact origin traversal"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut union : Array Name := #[]
  for owner in owners do
    let actual := names.filter (fun name ↦ originOf name == some owner)
    if actual.isEmpty then
      throwError m!"Empty #351 bridge actual-origin inventory: {owner}"
    for name in actual do
      let some info := full.find? name
        | throwError m!"Missing enumerated #351 bridge declaration: {name}"
      if kindOf info == "axiom" || info.type.hasMVar || info.type.hasFVar ||
          info.type.hasLooseBVars then
        throwError m!"Axiom or open elaborated type in #351 bridge origin: {name}"
      let axioms ← collectAxioms name
      unless axioms.all (fun ax ↦ allowed.contains ax) do
        throwError m!"Unexpected recursive #351 bridge axiom in {name}: {axioms}"
      for ax in axioms do
        unless union.contains ax do
          union := union.push ax
      let row := Json.mkObj [
        ("name", toJson name.toString), ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)), ("required", toJson (seen.contains name)),
        ("private", toJson (isPrivateName name)), ("exported", toJson (exported.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"OUTGOING_351_BRIDGES_ORIGIN {row.compress}"
  unless union.size == allowed.size && allowed.all (fun ax ↦ union.contains ax) do
    throwError m!"Wrong recursive #351 bridge axiom union: {union}"
  logInfo m!"OUTGOING_351_BRIDGES_AXIOM_UNION {union.qsort Name.quickLt}"
  logInfo m!"OUTGOING_351_BRIDGES_AUDIT_PASS owners={owners.size} required={seen.size} defs={defCount} theorems={thmCount} actual={names.size} private={(names.filter isPrivateName).size}"
