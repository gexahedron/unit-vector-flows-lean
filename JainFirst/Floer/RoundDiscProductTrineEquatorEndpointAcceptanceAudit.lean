module

import all JainFirst.Floer.RoundDiscEndpointChart
import all JainFirst.Floer.RoundDiscProductTrineEquatorVariation
import all JainFirst.Floer.RoundDiscProductTrineEquatorEndpoint
import all JainFirst.Floer.RoundDiscProductTrineEquatorEndpointAcceptance
import Lean

/-! Exhaustive audit of all declarations originating in the product endpoint
assembly, including private and generated declarations. The named checks
record the geometric bridge and the exact native-fibre endpoint theorem. -/

/-- info: 'JainFirst.NativeInterface.V2.discEndpointAcceptance_iff_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.discEndpointAcceptance_iff_charts

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorNativeVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorNativeVariation

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorEndpointReference_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorEndpointReference_chart

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorEndpointAcceptance_at_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorEndpointAcceptance_at_point

/-- info: 'JainFirst.NativeInterface.V2.roundTrineEquatorEndpointAcceptance_in_trineClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.roundTrineEquatorEndpointAcceptance_in_trineClass

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.RoundDiscEndpointChart,
    `JainFirst.Floer.RoundDiscProductTrineEquatorVariation,
    `JainFirst.Floer.RoundDiscProductTrineEquatorEndpoint,
    `JainFirst.Floer.RoundDiscProductTrineEquatorEndpointAcceptance]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Product endpoint module was not imported: {moduleName}"
  for name in names do
    let some idx := env.getModuleIdxFor? name | throwError m!"Missing module: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"REVISION43_DISC_AXIOMS {entry.compress}"
  logInfo m!"Product endpoint axiom audit passed for {names.size} declarations."
