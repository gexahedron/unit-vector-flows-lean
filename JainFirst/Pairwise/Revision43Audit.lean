module

import JainFirst.Pairwise.Revision43
import all JainFirst.Floer.RoundDiscEndpointChart
import all JainFirst.Floer.RoundDiscProductTrineEquatorEndpoint
import all JainFirst.Floer.RoundDiscProductTrineEquatorEndpointAcceptance
import all JainFirst.Floer.RoundDiscProductTrineEquatorVariation
import all JainFirst.Native.CompactCompanionWindow
import all JainFirst.Native.NativeKleinHilbertDerivative
import all JainFirst.Native.NativeKleinHilbertWeighted
import all JainFirst.Native.StripAnalysis.RelativeCompanionComplexWindow
import all JainFirst.Native.StripCompanionUniversalDetection
import all JainFirst.Pairwise.TrineKleinHilbertAmbientAction
import all JainFirst.Pairwise.TrineKleinHilbertAmbientContinuity
import all JainFirst.Pairwise.TrineKleinHilbertDerivative
import all JainFirst.Pairwise.TrineKleinHilbertSpatialCoefficients
import all JainFirst.Pairwise.TrineKleinHilbertSpatialIdentification
import all JainFirst.Pairwise.TrineKleinHilbertSpatialSection
import all JainFirst.Pairwise.TrineNativeCompanionFreeRegion
import Lean

/-!
# Exhaustive axiom audit for the revision 43 implementation

Every declaration originating in the new implementation modules is checked,
including private helpers, definitions, fields and generated declarations.
Only the three standard classical logical axioms are allowed.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.RoundDiscEndpointChart,
    `JainFirst.Floer.RoundDiscProductTrineEquatorEndpoint,
    `JainFirst.Floer.RoundDiscProductTrineEquatorEndpointAcceptance,
    `JainFirst.Floer.RoundDiscProductTrineEquatorVariation,
    `JainFirst.Native.CompactCompanionWindow,
    `JainFirst.Native.NativeKleinHilbertDerivative,
    `JainFirst.Native.NativeKleinHilbertWeighted,
    `JainFirst.Native.StripAnalysis.RelativeCompanionComplexWindow,
    `JainFirst.Native.StripCompanionUniversalDetection,
    `JainFirst.Pairwise.TrineKleinHilbertAmbientAction,
    `JainFirst.Pairwise.TrineKleinHilbertAmbientContinuity,
    `JainFirst.Pairwise.TrineKleinHilbertDerivative,
    `JainFirst.Pairwise.TrineKleinHilbertSpatialCoefficients,
    `JainFirst.Pairwise.TrineKleinHilbertSpatialIdentification,
    `JainFirst.Pairwise.TrineKleinHilbertSpatialSection,
    `JainFirst.Pairwise.TrineNativeCompanionFreeRegion]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Revision 43 module was not imported: {moduleName}"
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
    logInfo m!"REVISION43_AXIOMS {entry.compress}"
  logInfo m!"Revision 43 axiom audit passed for {names.size} declarations."
