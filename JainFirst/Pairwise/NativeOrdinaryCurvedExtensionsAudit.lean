module

public import JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryAllStageWeights
public import JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryLocalWeights
public import JainFirst.Pairwise.NativeOrdinaryCurvedLocalBoundary
public import JainFirst.Pairwise.NativeOrdinaryCurvedLocalEndpoint
import all JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryAllStageWeights
import all JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryLocalWeights
import all JainFirst.Pairwise.NativeOrdinaryCurvedLocalBoundary
import all JainFirst.Pairwise.NativeOrdinaryCurvedLocalEndpoint
import Lean

/-! Exhaustive actual-origin, exported-head, declaration-kind and recursive
standard-axiom audit of every supplied all-stage correction's quotient
coefficients, every original local regional state's coefficients,
the four original local diagonal boundary compactification
families, and their application
to the same ordinary-family graph endpoint. All private and generated
declarations from these four implementation origins are inventoried. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryAllStageWeights, #[
      (`JainFirst.Unconditional.StageGluing.Recovery.correctedQuotient,
        "definition"),
      (`JainFirst.Unconditional.StageGluing.Recovery.correctedQuotient_polygonClass,
        "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.exists_isCorrection_quotientCoefficientsNeck,
        "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_quotientExponentNeck,
        "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_quotientUnitMonomialNeck,
        "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_quotientStageWeightNeck,
        "theorem"),
      (`JainFirst.Unconditional.StageGluing.Recovery.allStageCorrectionFamily_exists_quotientStageWeightNeck,
        "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryLocalWeights, #[
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.TubeData,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.State,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.regionalMap,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.regionalClass,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.nativeRegionalClass,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.regionalMap_at_output,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.regionalMap_at_input,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.regionalMap_trace,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.regionalMap_boundary,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.nativeRegionalClass_eq_map,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.exists_relative_zero_homotopy,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.regionalClass_eq_zero,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.recoveryClass_eq_regionalClass,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.recoveryWeight_eq_regionalWeight,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.eventually_regionalClass_eq_add,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.eventually_regionalCoefficients,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.eventually_recoveryCoefficients,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.exists_commonNeck_regionalCoefficients,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.exists_commonNeck_recoveryCoefficients,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.originalPacket_brokenConfigurations_finite,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.originalPacket_exists_commonNeck_regionalCoefficients,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryLocalWeights.originalPacket_exists_commonNeck_recoveryCoefficients,
        "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedLocalBoundary, #[
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.chord,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.chordEquiv,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.chordFintype,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.physicalChord,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.physicalModuliHomeomorph,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.Rigid,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.rigidFintype,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.lowerPoint,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.upperPoint,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.LowerDisc,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.UpperDisc,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.OriginalClass,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.Boundary,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.boundaryClass,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.stripCoefficient,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.lowerCoefficient,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.upperCoefficient,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.boundaryWeight,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.evaluateClass,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.countMatrix,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.lowerPotential,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.upperPotential,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.HasRetainedIndexTwo,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.IndexTwoClassInterior,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.DiagonalCompactification,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.boundaryWeight_eq_evaluateClass,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.matrix_eq_original,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.sum_lowerCoefficient,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.sum_upperCoefficient,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.retainedIndex_eq_of_same_orbit,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.hasRetainedIndexTwo_mk_iff,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.matrix_square_offDiagonal_eq_zero,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.matrix_square_eq_diagonal_of_compactification,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.matrix_square_eq_zero_of_compactification,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.count_eq_zero_of_compactification,
        "theorem")]),
    (`JainFirst.Pairwise.NativeOrdinaryCurvedLocalEndpoint, #[
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.VertexCoefficientSymmetries,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.finiteCountWitness_of_local_compactifications,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.finiteCountWitness_of_generic_local_compactifications,
        "definition"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.baseCounts_eq_nativeBaseCounts,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.baseMatrix_eq_zero_of_compactification,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.generic_vertexCoefficientSymmetries,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.generic_baseMatrix_eq_zero_of_compactification,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.finiteCountWitness_stage_datum,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.intersection_of_local_compactifications,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.unitFlow_of_local_compactifications,
        "theorem"),
      (`JainFirst.Pairwise.NativeOrdinaryCurvedLocal.unitFlow_of_generic_local_compactifications,
        "theorem")])]
  unless owners.size == 4 do
    throwError "Ordinary curved-extensions audit requires exactly four implementation origins"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let kind : ConstantInfo → String
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate ordinary curved-extensions owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ordinary curved-extensions owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ordinary curved-extensions owner must be directly public-imported: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ordinary curved-extensions owner must be directly import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty ordinary curved-extensions actual-origin inventory: {owner}"
    for (name, expectedKind) in required do
      if seenRequired.contains name then
        throwError m!"Duplicate ordinary curved-extensions required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported ordinary curved-extensions public head: {name}"
      if isPrivateName name then
        throwError m!"Required ordinary curved-extensions head is private: {name}"
      unless names.contains name do
        throwError m!"Ordinary curved-extensions head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some ci =>
        unless kind ci == expectedKind do
          throwError m!"Wrong ordinary curved-extensions declaration kind for {name}: {kind ci}"
      | none => throwError m!"Missing ordinary curved-extensions declaration: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ordinary curved-extensions axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ORDINARY_CURVED_EXTENSIONS_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ORDINARY_CURVED_EXTENSIONS_ORIGIN {summary.compress}"
  unless seenRequired.size == 75 do
    throwError "Ordinary curved-extensions audit must check seventy-five explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ORDINARY_CURVED_EXTENSIONS_SUMMARY {summary.compress}"
