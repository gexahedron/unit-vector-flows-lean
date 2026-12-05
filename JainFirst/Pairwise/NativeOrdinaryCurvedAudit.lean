module

public import JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra
public import JainFirst.Pairwise.NativeOrdinaryCurvedParity
public import JainFirst.Pairwise.NativeOrdinaryCurvedBoundary
public import JainFirst.Pairwise.NativeOrdinaryCurvedConvention
public import JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint
import all JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra
import all JainFirst.Pairwise.NativeOrdinaryCurvedParity
import all JainFirst.Pairwise.NativeOrdinaryCurvedBoundary
import all JainFirst.Pairwise.NativeOrdinaryCurvedConvention
import all JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint
import Lean

/-! Exhaustive actual-origin and exported-head audit of the ordinary curved
boundary reduction.  Every originating declaration, including private and
generated constants, is recursively checked against the standard three axioms.
All named mathematical definitions and theorem heads must be public, have the
recorded actual module owner, and have the recorded declaration kind. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra,
    `JainFirst.Pairwise.NativeOrdinaryCurvedParity,
    `JainFirst.Pairwise.NativeOrdinaryCurvedBoundary,
    `JainFirst.Pairwise.NativeOrdinaryCurvedConvention,
    `JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint]
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.Broken, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.DiscEnd, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.Boundary, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.matrix, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.brokenWeight, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.discWeight, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.boundaryWeight, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.sum_brokenWeight, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.sum_diagonal_subtype, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.sum_discWeight, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.sum_boundaryWeight, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.matrix_square_entry_of_boundary_zero, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra, `JainFirst.Pairwise.NativeOrdinaryCurvedAlgebra.matrix_square_of_boundary_zero, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedParity, `JainFirst.Pairwise.NativeOrdinaryCurvedParity.sum_eq_zero_of_classwiseEven, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedParity, `JainFirst.Pairwise.NativeOrdinaryCurvedParity.sum_eq_zero_of_compactification, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedParity, `JainFirst.Pairwise.NativeOrdinaryCurvedParity.matrix_square_of_compactification, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.lowerPoint, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.upperPoint, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.LowerDisc, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.UpperDisc, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.OriginalClass, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.Boundary, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.boundaryClass, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.stripCoefficient, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.lowerCoefficient, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.upperCoefficient, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.boundaryWeight, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.evaluateClass, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.boundaryWeight_eq_evaluateClass, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.matrix_eq_original, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.lowerPotential, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.upperPotential, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.sum_lowerCoefficient, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.sum_upperCoefficient, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.sum_boundaryWeight, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.HasRetainedIndexTwo, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.retainedIndex_eq_of_same_orbit, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.hasRetainedIndexTwo_mk_iff, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.IndexTwoClassInterior, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.BoundaryCompactification, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.matrix_square_eq_diagonal_of_compactification, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.matrix_square_eq_zero_of_compactification, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedBoundary, `JainFirst.Pairwise.NativeOrdinaryCurved.differential_square_eq_zero_of_compactification, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedConvention, `JainFirst.Pairwise.NativeOrdinaryCurved.paperCountMatrix, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedConvention, `JainFirst.Pairwise.NativeOrdinaryCurved.paperCountMatrix_eq_transpose, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedConvention, `JainFirst.Pairwise.NativeOrdinaryCurved.paperCountMatrix_representative_ends, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedConvention, `JainFirst.Pairwise.NativeOrdinaryCurved.paperCountMatrix_square_eq_diagonal_of_compactification, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedConvention, `JainFirst.Pairwise.NativeOrdinaryCurved.paperCountMatrix_square_eq_zero_of_compactification, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedConvention, `JainFirst.Pairwise.NativeOrdinaryCurved.paperDifferential, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedConvention, `JainFirst.Pairwise.NativeOrdinaryCurved.paperDifferential_square_eq_zero_of_compactification, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint, `JainFirst.Pairwise.NativeOrdinaryCurved.allStage_square_of_compactifications, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint, `JainFirst.Pairwise.NativeOrdinaryCurved.finiteCountWitness_of_compactifications, false),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint, `JainFirst.Pairwise.NativeOrdinaryCurved.finiteCountWitness_stage_datum, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint, `JainFirst.Pairwise.NativeOrdinaryCurved.intersection_of_compactifications, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint, `JainFirst.Pairwise.NativeOrdinaryCurved.unitFlow_of_compactifications, true),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint, `JainFirst.Pairwise.NativeOrdinaryCurved.unitFlow_of_generic_compactifications, true)]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  for (owner, name, theoremHead) in required do
    unless owners.contains owner do
      throwError m!"Unknown ordinary-curved owner for {name}: {owner}"
    if seen.contains name then
      throwError m!"Duplicate ordinary-curved required head: {name}"
    seen := seen.push name
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported ordinary-curved head: {name}"
    if isPrivateName name then
      throwError m!"Required ordinary-curved head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"No actual owner for ordinary-curved head: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Wrong actual ordinary-curved owner for {name}"
    match fullEnv.find? name with
    | some (.thmInfo _) =>
      unless theoremHead do throwError m!"Definition became a theorem: {name}"
    | some (.defnInfo _) =>
      if theoremHead then throwError m!"Theorem became a definition: {name}"
    | _ => throwError m!"Unexpected ordinary-curved declaration kind: {name}"
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary-curved implementation module: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary-curved owner is not a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary-curved owner is not a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty ordinary-curved actual-origin inventory: {owner}"
    let mut observed : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary-curved axiom in {name}: {axiomName}"
        unless observed.contains axiomName do observed := observed.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (seen.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ORDINARY_CURVED_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson ((required.filter (fun row ↦ row.1 == owner)).size)),
      ("distinct_axioms", toJson ((observed.qsort Name.quickLt).map Name.toString))]
    logInfo m!"ORDINARY_CURVED_ORIGIN {summary.compress}"
