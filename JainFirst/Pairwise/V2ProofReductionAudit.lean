module

public import JainFirst.Pairwise.RawStripExactness
public import JainFirst.Pairwise.RawFiniteStageCountEndpoint
public import JainFirst.Pairwise.RawGenericFiniteEndpoint
public import JainFirst.Pairwise.RetractedEdgeComparison
public import JainFirst.Pairwise.RetractedFiniteStageCountEndpoint
public import JainFirst.Pairwise.OneDiagonalVertexCancellation
public import JainFirst.Pairwise.RationalGraphCirculation
public import JainFirst.Pairwise.RationalRetractedFiniteEndpoint
import all JainFirst.Pairwise.RawStripExactness
import all JainFirst.Pairwise.RawFiniteStageCountEndpoint
import all JainFirst.Pairwise.RawGenericFiniteEndpoint
import all JainFirst.Pairwise.RetractedEdgeComparison
import all JainFirst.Pairwise.RetractedFiniteStageCountEndpoint
import all JainFirst.Pairwise.OneDiagonalVertexCancellation
import all JainFirst.Pairwise.RationalGraphCirculation
import all JainFirst.Pairwise.RationalRetractedFiniteEndpoint
import Lean

/-! Exhaustive origin-module axiom audit of every declaration contributed
by the v2 proof reduction, including generated and private declarations.
This checks axiom dependence; it does not certify geometric construction
of the explicit native-count and counted-retract hypotheses. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let modules : Array Name := #[
    `JainFirst.Pairwise.RawStripExactness,
    `JainFirst.Pairwise.RawFiniteStageCountEndpoint,
    `JainFirst.Pairwise.RawGenericFiniteEndpoint,
    `JainFirst.Pairwise.RetractedEdgeComparison,
    `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint,
    `JainFirst.Pairwise.OneDiagonalVertexCancellation,
    `JainFirst.Pairwise.RationalGraphCirculation,
    `JainFirst.Pairwise.RationalRetractedFiniteEndpoint]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.TwoBlockAcyclicity.lower_of_total_and_upper_of_cross,
      `JainFirst.Pairwise.RawStripExactness, "theorem"),
    (`JainFirst.Pairwise.TwoBlockAcyclicity.upper_of_total_and_lower_of_cross,
      `JainFirst.Pairwise.RawStripExactness, "theorem"),
    (`JainFirst.Pairwise.TwoBlockAcyclicity.total_of_upper_and_lower_of_cross,
      `JainFirst.Pairwise.RawStripExactness, "theorem"),
    (`JainFirst.Pairwise.EdgeComparison.torus_acyclic_of_cross,
      `JainFirst.Pairwise.RawStripExactness, "theorem"),
    (`JainFirst.Pairwise.RawFiniteCountWitness,
      `JainFirst.Pairwise.RawFiniteStageCountEndpoint, "inductive"),
    (`JainFirst.Pairwise.RawFiniteCountWitness.base_nonacyclic,
      `JainFirst.Pairwise.RawFiniteStageCountEndpoint, "theorem"),
    (`JainFirst.Pairwise.RawFiniteCountWitness.stage_nonacyclic,
      `JainFirst.Pairwise.RawFiniteStageCountEndpoint, "theorem"),
    (`JainFirst.Pairwise.RawFiniteCountWitness.intersection,
      `JainFirst.Pairwise.RawFiniteStageCountEndpoint, "theorem"),
    (`JainFirst.Pairwise.RawFiniteCountWitness.withSquare,
      `JainFirst.Pairwise.RawFiniteStageCountEndpoint, "definition"),
    (`JainFirst.Pairwise.FiniteCountWitness.toRawFiniteCountWitness,
      `JainFirst.Pairwise.RawFiniteStageCountEndpoint, "definition"),
    (`JainFirst.Pairwise.RawGenericFiniteCountWitnessConstruction,
      `JainFirst.Pairwise.RawGenericFiniteEndpoint, "definition"),
    (`JainFirst.Pairwise.GenericFiniteCountWitnessConstruction.toRaw,
      `JainFirst.Pairwise.RawGenericFiniteEndpoint, "theorem"),
    (`JainFirst.Pairwise.jainFirstConjecture_of_rawGenericFiniteCountWitnesses,
      `JainFirst.Pairwise.RawGenericFiniteEndpoint, "theorem"),
    (`JainFirst.Pairwise.ChainRetract.refl,
      `JainFirst.Pairwise.RetractedEdgeComparison, "definition"),
    (`JainFirst.Pairwise.RetractedEdgeComparison,
      `JainFirst.Pairwise.RetractedEdgeComparison, "inductive"),
    (`JainFirst.Pairwise.RetractedEdgeComparison.torus_acyclic,
      `JainFirst.Pairwise.RetractedEdgeComparison, "theorem"),
    (`JainFirst.Pairwise.EdgeComparison.toRetractedEdgeComparison,
      `JainFirst.Pairwise.RetractedEdgeComparison, "definition"),
    (`JainFirst.Pairwise.RetractedFiniteCountWitness,
      `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint, "inductive"),
    (`JainFirst.Pairwise.RetractedFiniteCountWitness.base_nonacyclic,
      `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint, "theorem"),
    (`JainFirst.Pairwise.RetractedFiniteCountWitness.stage_nonacyclic,
      `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint, "theorem"),
    (`JainFirst.Pairwise.RetractedFiniteCountWitness.intersection,
      `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint, "theorem"),
    (`JainFirst.Pairwise.RawFiniteCountWitness.toRetractedFiniteCountWitness,
      `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint, "definition"),
    (`JainFirst.Pairwise.RetractedGenericFiniteCountWitnessConstruction,
      `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint, "definition"),
    (`JainFirst.Pairwise.RawGenericFiniteCountWitnessConstruction.toRetracted,
      `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint, "theorem"),
    (`JainFirst.Pairwise.jainFirstConjecture_of_retractedGenericFiniteCountWitnesses,
      `JainFirst.Pairwise.RetractedFiniteStageCountEndpoint, "theorem"),
    (`JainFirst.Pairwise.SemilinearVertexCancellation.coefficients_eq_zero_of_one_product_swap_and_reversal,
      `JainFirst.Pairwise.OneDiagonalVertexCancellation, "theorem"),
    (`JainFirst.Pairwise.SemilinearVertexCancellation.coefficients_eq_zero_of_one_diagonal_swap_and_reversal,
      `JainFirst.Pairwise.OneDiagonalVertexCancellation, "theorem"),
    (`JainFirst.Pairwise.SemilinearVertexCancellation.differential_eq_zero_of_one_diagonal_swap_and_reversal,
      `JainFirst.Pairwise.OneDiagonalVertexCancellation, "theorem"),
    (`JainFirst.Pairwise.RationalCirculation.indexedBinary,
      `JainFirst.Pairwise.RationalGraphCirculation, "definition"),
    (`JainFirst.Pairwise.RationalCirculation.indexedBinary_self,
      `JainFirst.Pairwise.RationalGraphCirculation, "theorem"),
    (`JainFirst.Pairwise.RationalCirculation.circulation,
      `JainFirst.Pairwise.RationalGraphCirculation, "definition"),
    (`JainFirst.Pairwise.RationalCirculation.circulation_val,
      `JainFirst.Pairwise.RationalGraphCirculation, "theorem"),
    (`JainFirst.Pairwise.RationalCirculation.circulation_conserved,
      `JainFirst.Pairwise.RationalGraphCirculation, "theorem"),
    (`JainFirst.Pairwise.RationalCirculation.circulation_vertex,
      `JainFirst.Pairwise.RationalGraphCirculation, "theorem"),
    (`JainFirst.Pairwise.RationalRetractedFiniteCountWitnessConstruction,
      `JainFirst.Pairwise.RationalRetractedFiniteEndpoint, "definition"),
    (`JainFirst.Pairwise.jainFirstConjecture_of_rationalRetractedFiniteCountWitnesses,
      `JainFirst.Pairwise.RationalRetractedFiniteEndpoint, "theorem")]
  unless modules.size == 8 && required.size == 36 do
    throwError "V2 proof reduction audit must check eight owners and 36 required public heads"
  unless (required.filter (fun row ↦ row.2.2 == "theorem")).size == 23 &&
      (required.filter (fun row ↦ row.2.2 == "definition")).size == 10 &&
      (required.filter (fun row ↦ row.2.2 == "inductive")).size == 3 do
    throwError "V2 proof reduction public-head kind inventory has changed"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let names := fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains fullEnv.header.moduleNames[idx.toNat]! then acc.push name else acc
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for moduleName in modules do
    unless fullEnv.header.moduleNames.contains moduleName do
      throwError m!"V2 proof reduction audit did not import {moduleName}"
    unless env.imports.any (fun imp ↦ imp.module == moduleName && imp.isExported) &&
        env.imports.any (fun imp ↦ imp.module == moduleName && imp.importAll) do
      throwError m!"V2 proof reduction owner needs direct public and import-all imports: {moduleName}"
    unless names.any (fun name ↦
        (fullEnv.getModuleIdxFor? name).any
          (fun idx ↦ fullEnv.header.moduleNames[idx.toNat]! == moduleName)) do
      throwError m!"V2 proof reduction audit found no declarations in {moduleName}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate required V2 proof reduction public head: {name}"
    seenRequired := seenRequired.push name
    unless modules.contains owner && fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing, non-exported or unowned V2 proof reduction public head: {name}"
    if isPrivateName name then
      throwError m!"Required V2 proof reduction public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required V2 proof reduction public head has no owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required V2 proof reduction public head has wrong owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required V2 proof reduction public head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required V2 proof reduction public head has wrong kind: {name}"
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"V2 proof reduction audit passed for {names.size} declarations in {modules.size} owned modules; all {required.size} required public heads have their original module and expected declaration kind."
