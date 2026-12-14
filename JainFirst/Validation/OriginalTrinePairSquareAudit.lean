module

public import JainFirst.Validation.OriginalTrinePairSquareInterior
public import JainFirst.Validation.OriginalTrinePairSquareCharts
public import JainFirst.Validation.OriginalTrinePairSquareOneLevel
public import JainFirst.Validation.OriginalTrinePairSquareTwoLevels
public import JainFirst.Validation.OriginalTrinePairSquareHeldCollar
public import JainFirst.Validation.OriginalTrinePairSquareHeldRay
public import JainFirst.Validation.OriginalTrinePairSquareReadingSeparation
public import JainFirst.Validation.OriginalTrinePairSquareDisc
public import JainFirst.Validation.OriginalTrinePairSquareEnds
import all JainFirst.Validation.OriginalTrinePairSquareInterior
import all JainFirst.Validation.OriginalTrinePairSquareCharts
import all JainFirst.Validation.OriginalTrinePairSquareOneLevel
import all JainFirst.Validation.OriginalTrinePairSquareTwoLevels
import all JainFirst.Validation.OriginalTrinePairSquareHeldCollar
import all JainFirst.Validation.OriginalTrinePairSquareHeldRay
import all JainFirst.Validation.OriginalTrinePairSquareReadingSeparation
import all JainFirst.Validation.OriginalTrinePairSquareDisc
import all JainFirst.Validation.OriginalTrinePairSquareEnds
import Lean

/-!
Audit the original retained trine packet's native PairSquare.Ends receiver.
The common weight cap is upstream of the packet. The broken carrier is
chronological and the fixed-class alternatives use the full native labels.
Inventory all nine owner modules, including generated and private bodies.
Check the public projections of the existing target as an external contract,
not as new declarations or as evidence for a separate incidence comparison.
-/

open Lean Elab Command

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Validation.OriginalTrinePairSquareInterior,
    `JainFirst.Validation.OriginalTrinePairSquareCharts,
    `JainFirst.Validation.OriginalTrinePairSquareOneLevel,
    `JainFirst.Validation.OriginalTrinePairSquareTwoLevels,
    `JainFirst.Validation.OriginalTrinePairSquareHeldCollar,
    `JainFirst.Validation.OriginalTrinePairSquareHeldRay,
    `JainFirst.Validation.OriginalTrinePairSquareReadingSeparation,
    `JainFirst.Validation.OriginalTrinePairSquareDisc,
    `JainFirst.Validation.OriginalTrinePairSquareEnds]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.NativeLimitUniqueness.retained_pairSquare_interior, `JainFirst.Validation.OriginalTrinePairSquareInterior, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retainedPairSquareIndexTwo, `JainFirst.Validation.OriginalTrinePairSquareCharts, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_charts, `JainFirst.Validation.OriginalTrinePairSquareCharts, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_one_level, `JainFirst.Validation.OriginalTrinePairSquareOneLevel, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retainedPairSquareBroken, `JainFirst.Validation.OriginalTrinePairSquareTwoLevels, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_two_levels, `JainFirst.Validation.OriginalTrinePairSquareTwoLevels, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retainedPairSquareCarrier, `JainFirst.Validation.OriginalTrinePairSquareHeldCollar, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retainedPairSquareGlue, `JainFirst.Validation.OriginalTrinePairSquareHeldCollar, "definition"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_glue_chart, `JainFirst.Validation.OriginalTrinePairSquareHeldCollar, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_recovery, `JainFirst.Validation.OriginalTrinePairSquareHeldCollar, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_covers, `JainFirst.Validation.OriginalTrinePairSquareHeldCollar, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_collar_cap, `JainFirst.Validation.OriginalTrinePairSquareHeldRay, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_continuous, `JainFirst.Validation.OriginalTrinePairSquareHeldRay, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_converges, `JainFirst.Validation.OriginalTrinePairSquareHeldRay, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_unique, `JainFirst.Validation.OriginalTrinePairSquareReadingSeparation, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_separate, `JainFirst.Validation.OriginalTrinePairSquareReadingSeparation, "theorem"),
    (`JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.nativePair_minimal_and_eventually_sourceClass, `JainFirst.Validation.OriginalTrinePairSquareDisc, "theorem"),
    (`JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_ends, `JainFirst.Validation.OriginalTrinePairSquareEnds, "theorem")]
  let privateHeads : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.NativeInteriorCharts.model_stratum_locallyReal, `JainFirst.Validation.OriginalTrinePairSquareCharts, "theorem"),
    (`JainFirst.Pairwise.TrineAmbient.nativePairMinimalDiscClass, `JainFirst.Validation.OriginalTrinePairSquareDisc, "theorem")]
  let sourceInstances : Array Name := #[]
  let guarded : Array Name := #[
    `JainFirst.Unconditional.NativeLimitUniqueness.retained_pairSquare_interior,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_charts,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_one_level,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_two_levels,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_glue_chart,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_recovery,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_covers,
    `JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_collar_cap,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_continuous,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_converges,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_unique,
    `JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_separate,
    `JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile.nativePair_minimal_and_eventually_sourceClass,
    `JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_ends]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Only implicit Init imports are outside this literal ordered roster.
  let directEdgeRows : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module, i.isExported, i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.OriginalTrinePairSquareInterior, true, false),
    (`JainFirst.Validation.OriginalTrinePairSquareCharts, true, false),
    (`JainFirst.Validation.OriginalTrinePairSquareOneLevel, true, false),
    (`JainFirst.Validation.OriginalTrinePairSquareTwoLevels, true, false),
    (`JainFirst.Validation.OriginalTrinePairSquareHeldCollar, true, false),
    (`JainFirst.Validation.OriginalTrinePairSquareHeldRay, true, false),
    (`JainFirst.Validation.OriginalTrinePairSquareReadingSeparation, true, false),
    (`JainFirst.Validation.OriginalTrinePairSquareDisc, true, false),
    (`JainFirst.Validation.OriginalTrinePairSquareEnds, true, false),
    (`JainFirst.Validation.OriginalTrinePairSquareInterior, false, true),
    (`JainFirst.Validation.OriginalTrinePairSquareCharts, false, true),
    (`JainFirst.Validation.OriginalTrinePairSquareOneLevel, false, true),
    (`JainFirst.Validation.OriginalTrinePairSquareTwoLevels, false, true),
    (`JainFirst.Validation.OriginalTrinePairSquareHeldCollar, false, true),
    (`JainFirst.Validation.OriginalTrinePairSquareHeldRay, false, true),
    (`JainFirst.Validation.OriginalTrinePairSquareReadingSeparation, false, true),
    (`JainFirst.Validation.OriginalTrinePairSquareDisc, false, true),
    (`JainFirst.Validation.OriginalTrinePairSquareEnds, false, true),
    (`Lean, false, false)]
  let recordedImports : Array (Name × Array (Name × Bool × Bool)) := #[
    (`JainFirst.Validation.OriginalTrinePairSquareInterior, #[
      (`JainFirst.Pairwise.PairSquareSupport, true, false),
      (`JainFirst.Pairwise.NativeLabelEquiv, true, false),
      (`JainFirst.Floer.StripQuotientClass, true, false),
      (`JainFirst.Unconditional.NativeInteriorLimitIdentity.RetainedTrine, true, false),
      (`JainFirst.Unconditional.NativeLimitUniqueness.StripNative, false, false),
      (`JainFirst.Unconditional.NativeLimitUniqueness.Reading, false, false),
      (`JainFirst.Unconditional.Extraction.InteriorBuildings, false, true),
      (`JainFirst.Unconditional.Extraction.Interface, false, true),
      (`JainFirst.NativeInterface.V2.Rigid, false, true),
      (`JainFirst.Floer.GeometricCounts, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`JainFirst.Floer.StripQuotientClass, false, true)]),
    (`JainFirst.Validation.OriginalTrinePairSquareCharts, #[
      (`JainFirst.Pairwise.PairSquareSupport, true, false),
      (`JainFirst.Pairwise.NativeLabelEquiv, true, false),
      (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Input, true, false),
      (`JainFirst.Floer.StripQuotientClass, true, false),
      (`JainFirst.Pairwise.TrineHeightCriticalWeight, false, false),
      (`JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, false, false),
      (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, false, false),
      (`JainFirst.Pairwise.NativeLabelEquiv, false, true),
      (`JainFirst.Pairwise.TrineLowEnergyWeights, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`JainFirst.Floer.StripQuotientClass, false, true),
      (`Mathlib.Topology.Homeomorph.Lemmas, false, false)]),
    (`JainFirst.Validation.OriginalTrinePairSquareOneLevel, #[
      (`JainFirst.Validation.OriginalTrinePairSquareCharts, true, false),
      (`JainFirst.Pairwise.TrineHeightSingleSelectedConvergence, true, false),
      (`JainFirst.Pairwise.TrineHeightCriticalWeight, false, false),
      (`JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, false, false),
      (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, false, false),
      (`JainFirst.Pairwise.NativeLabelEquiv, false, true),
      (`JainFirst.Pairwise.TrineLowEnergyWeights, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`JainFirst.Floer.StripQuotientClass, false, true)]),
    (`JainFirst.Validation.OriginalTrinePairSquareTwoLevels, #[
      (`JainFirst.Validation.OriginalTrinePairSquareCharts, true, false),
      (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking, true, false),
      (`JainFirst.Unconditional.Gluing.M1Reduction, true, false),
      (`JainFirst.Pairwise.TrineHeightCriticalWeight, false, false),
      (`JainFirst.Pairwise.NativeLabelEquiv, false, true),
      (`JainFirst.Pairwise.TrineLowEnergyWeights, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`JainFirst.Floer.StripQuotientClass, false, true),
      (`Mathlib.Topology.UniformSpace.LocallyUniformConvergence, false, false),
      (`Mathlib.Tactic.Ring, false, false)]),
    (`JainFirst.Validation.OriginalTrinePairSquareHeldCollar, #[
      (`JainFirst.Validation.OriginalTrinePairSquareTwoLevels, true, false),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar, true, false),
      (`JainFirst.Pairwise.NativeTrineSliceClosenessQuotient, false, false),
      (`JainFirst.Unconditional.NativeStripConvergence.FaceReading, false, false),
      (`JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, false, false),
      (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, false, false),
      (`JainFirst.Pairwise.TrineHeightCriticalWeight, false, false),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar, false, true),
      (`JainFirst.Pairwise.NativeLabelEquiv, false, true),
      (`JainFirst.Pairwise.TrineLowEnergyWeights, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`JainFirst.Floer.StripQuotientClass, false, true),
      (`Mathlib.Topology.Homeomorph.Lemmas, false, false)]),
    (`JainFirst.Validation.OriginalTrinePairSquareHeldRay, #[
      (`JainFirst.Validation.OriginalTrinePairSquareHeldCollar, true, false),
      (`JainFirst.Pairwise.NativeTrineCoherentCollarSelected, true, false),
      (`JainFirst.Pairwise.NativeTrineCoherentConvergence, false, false),
      (`JainFirst.Unconditional.BrokenCollarFullConvergence.Generic, false, false),
      (`JainFirst.Unconditional.NativeStripConvergence.SphereCharts, false, false),
      (`JainFirst.Pairwise.NativeTrineCoherentCollar, false, true),
      (`JainFirst.Pairwise.NativeLabelEquiv, false, true),
      (`JainFirst.Pairwise.TrineLowEnergyWeights, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`Mathlib.Topology.ContinuousOn, false, false)]),
    (`JainFirst.Validation.OriginalTrinePairSquareReadingSeparation, #[
      (`JainFirst.Validation.OriginalTrinePairSquareTwoLevels, true, false),
      (`JainFirst.Unconditional.NativeLimitUniqueness.Reading, false, false),
      (`JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslationCore, false, false),
      (`JainFirst.Unconditional.NativeInteriorLimitIdentity.QuotientLift, false, false),
      (`JainFirst.Unconditional.NativeInteriorLimitIdentity.BodyValues, false, false),
      (`JainFirst.Unconditional.NativeInteriorLimitIdentity.RetainedEnergy, false, false),
      (`JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum, false, false),
      (`JainFirst.Pairwise.NativeLabelEquiv, false, true),
      (`JainFirst.Pairwise.TrineLowEnergyWeights, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`JainFirst.Floer.StripCore, false, true),
      (`JainFirst.Floer.StripQuotientClass, false, true)]),
    (`JainFirst.Validation.OriginalTrinePairSquareDisc, #[
      (`JainFirst.Pairwise.TrineHeightCriticalClassConservation, true, false),
      (`JainFirst.Pairwise.NativeHeightTrineCounts, true, false),
      (`JainFirst.Pairwise.NativeHeightTorusCounts, true, false),
      (`JainFirst.Pairwise.PairSquareSupport, true, false),
      (`JainFirst.Pairwise.TrineHeightCriticalDiscClasses, false, true)]),
    (`JainFirst.Validation.OriginalTrinePairSquareEnds, #[
      (`JainFirst.Validation.OriginalTrinePairSquareHeldRay, true, false),
      (`JainFirst.Validation.OriginalTrinePairSquareInterior, false, false),
      (`JainFirst.Validation.OriginalTrinePairSquareOneLevel, false, false),
      (`JainFirst.Validation.OriginalTrinePairSquareReadingSeparation, false, false),
      (`JainFirst.Validation.OriginalTrinePairSquareDisc, false, false),
      (`JainFirst.Pairwise.TrineHeightCriticalDiscSelection, false, false),
      (`JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessBudget, false, false),
      (`JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain, false, false),
      (`JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles, false, false),
      (`JainFirst.Floer.HamiltonianStationaryStripCore, false, false),
      (`JainFirst.Pairwise.NativeLabelEquiv, false, true),
      (`JainFirst.Pairwise.TrineLowEnergyWeights, false, true),
      (`JainFirst.Floer.StripTopologyCore, false, true),
      (`JainFirst.Floer.StripQuotientClass, false, true)])]
  unless fullEnv.header.mainModule == `JainFirst.Validation.OriginalTrinePairSquareAudit &&
      fullEnv.header.isModule && directEdgeRows env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Unexpected retained trine pair-square audit module or direct imports"
  unless owners.size == 9 && recordedImports.map Prod.fst == owners &&
      required.size == 18 && privateHeads.size == 2 && sourceInstances.size == 0 &&
      guarded.size == 14 && expectedAudit.size == 19 &&
      (required.filter (fun r ↦ r.2.2 == "theorem")).size == 14 &&
      (required.filter (fun r ↦ r.2.2 == "definition")).size == 4 &&
      privateHeads.all (fun r ↦ r.2.2 == "theorem") do
    throwError "Wrong retained trine pair-square audit manifest size, kind or origin order"
  let mut seenInstances : Array Name := #[]
  for name in sourceInstances do
    if seenInstances.contains name || guarded.contains name ||
        !(required.any (fun r ↦ r.1 == name)) then
      throwError m!"Duplicate, guarded or unbound source instance: {name}"
    seenInstances := seenInstances.push name
  let mut seenGuards : Array Name := #[]
  for name in guarded do
    if seenGuards.contains name || !(required.any (fun r ↦ r.1 == name)) then
      throwError m!"Duplicate or unbound source guard: {name}"
    seenGuards := seenGuards.push name
  let mut seenOwners : Array Name := #[]
  let mut explicitEdgeCount := 0
  for (owner, expected) in recordedImports do
    if seenOwners.contains owner then
      throwError m!"Duplicate retained trine pair-square implementation module: {owner}"
    seenOwners := seenOwners.push owner
    let some idx := fullEnv.getModuleIdx? owner |
      throwError m!"Missing implementation module: {owner}"
    let data := fullEnv.header.moduleData[idx.toNat]!
    let effective := fullEnv.header.modules[idx.toNat]!
    unless effective.module == owner && effective.isExported && effective.importAll &&
        effective.hasData && data.isModule && directEdgeRows data.imports == expected &&
        !(data.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
      throwError m!"Missing public/import-all data or incorrect direct ancestry: {owner}"
    explicitEdgeCount := explicitEdgeCount + expected.size
    let row := Json.mkObj [("module", toJson owner.toString),
      ("imports", toJson (expected.map (fun i ↦ Json.mkObj [
        ("module", toJson i.1.toString), ("public", toJson i.2.1), ("all", toJson i.2.2)])))]
    logInfo m!"TRINE_PAIR_SQUARE_IMPORTS {row.compress}"
  unless explicitEdgeCount == 97 do
    throwError "Different retained trine pair-square implementation import count"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let closedExpr : Expr → Bool := fun e ↦
    !(e.hasMVar || e.hasFVar || e.hasLooseBVars)
  let actualOrigin : Name → Option Name := fun name ↦
    (fullEnv.getModuleIdxFor? name).map (fun idx ↦ fullEnv.header.moduleNames[idx.toNat]!)
  let render : Expr → CommandElabM String := fun e ↦ liftTermElabM do
    withOptions (fun opts =>
      let opts := opts.setBool `pp.deepTerms true
      let opts := opts.set `pp.maxSteps (1000000 : Nat)
      let opts := opts.setBool `pp.proofs true
      let opts := opts.setBool `pp.funBinderTypes true
      opts.setBool `pp.letVarTypes true) do
      return (← Meta.ppExpr e).pretty (width := 1000000)
  -- These are stock projections, not declarations credited to our roots.
  let endsName := `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends
  let stockOrigin := `JainFirst.Pairwise.PairSquareSupport
  let fields : Array (Name × Name) := #[
    (`interior, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.interior),
    (`charts, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.charts),
    (`broken, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.broken),
    (`unique, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.unique),
    (`separate, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.separate),
    (`compact, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.compact),
    (`neck, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.neck),
    (`glue, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.glue),
    (`continuous, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.continuous),
    (`recovery, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.recovery),
    (`converges, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.converges),
    (`covers, `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends.covers)]
  let some shape := getStructureInfo? publicEnv endsName |
    throwError "Missing public PairSquare.Ends structure"
  unless fields.size == 12 && shape.fieldNames == fields.map Prod.fst &&
      actualOrigin endsName == some stockOrigin && publicEnv.contains endsName do
    throwError "Wrong target owner or PairSquare.Ends field order"
  for (fieldName, projName) in fields do
    let some projInfo := publicEnv.find? projName |
      throwError m!"Missing exported PairSquare.Ends field: {projName}"
    unless getProjFnForField? publicEnv endsName fieldName == some projName &&
        actualOrigin projName == some stockOrigin && closedExpr projInfo.type do
      throwError m!"Wrong or open PairSquare.Ends field: {projName}"
  let terminal := `JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_ends
  let terminalRefs : Array Name := #[
    `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Ends,
    `JainFirst.Pairwise.NativeTorusWeights.PairSquare.total,
    `JainFirst.Pairwise.NativeTorusWeights.PairSquare.Minimal,
    `JainFirst.Unconditional.NativeInteriorCharts.retainedPairSquareIndexTwo,
    `JainFirst.Unconditional.NativeInteriorCharts.retainedPairSquareBroken,
    `JainFirst.Unconditional.NativeInteriorCharts.retainedPairSquareGlue,
    `JainFirst.Unconditional.NativeTrineIndexTwoBreaking.RetainedInput,
    `JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily]
  let some termInfo := publicEnv.find? terminal |
    throwError "Missing exported retained Ends theorem"
  let used := termInfo.type.getUsedConstants
  unless guarded.contains terminal && actualOrigin terminal == some owners[8]! &&
      terminalRefs.size == 8 && terminalRefs.all (fun n ↦ used.contains n) do
    throwError "Terminal type lost a required retained-input, chart or native-label head"
  let endContract := Json.mkObj [
    ("stock_module", toJson stockOrigin.toString), ("structure", toJson endsName.toString),
    ("projections", toJson (fields.map (fun f ↦ f.2.toString))),
    ("terminal", toJson terminal.toString),
    ("type_heads", toJson (terminalRefs.map Name.toString))]
  logInfo m!"TRINE_PAIR_SQUARE_CONTRACT {endContract.compress}"
  -- Never assume a fixed private-name ordinal. Check both the module record
  -- and the kernel origin; source names alone are not an ownership test.
  let resolvePrivate : Name → Name → CommandElabM Name := fun owner userName ↦ do
    let some idx := fullEnv.getModuleIdx? owner |
      throwError m!"Unknown module for private declaration {userName}: {owner}"
    let data := fullEnv.header.moduleData[idx.toNat]!
    let found := data.constNames.filter fun n ↦ isPrivateName n && privateToUserName n == userName
    unless found.size == 1 do
      throwError m!"Expected one private {userName} in {owner}, found {found.size}"
    let n := found[0]!
    unless actualOrigin n == some owner && fullEnv.contains n && !(publicEnv.contains n) do
      throwError m!"Private declaration absent, exported, or resolved to another owner: {n}"
    return n
  let mut seenPublic : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenPublic.contains name || isPrivateName name then
      throwError m!"Duplicate or private required public head: {name}"
    seenPublic := seenPublic.push name
    unless owners.contains owner && actualOrigin name == some owner && publicEnv.contains name do
      throwError m!"Wrong owner or missing public export: {name}"
    let some info := fullEnv.find? name |
      throwError m!"Missing full declaration: {name}"
    unless kindOf info == expectedKind && closedExpr info.type do
      throwError m!"Wrong kind or open type: {name}"
    unless (expectedKind == "definition" && !(seenGuards.contains name)) ||
        (expectedKind == "theorem" && seenGuards.contains name) do
      throwError m!"Missing role for required declaration: {name}"
    let some exported := publicEnv.find? name |
      throwError m!"Missing exported type: {name}"
    unless exported.type == info.type && exported.levelParams == info.levelParams do
      throwError m!"Exported type differs from the original type: {name}"
    let signature ← render info.type
    if signature.contains '⋯' then
      throwError m!"Incomplete signature rendering: {name}"
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("source_instance", toJson (seenInstances.contains name)),
      ("literal_guard", toJson (seenGuards.contains name)),
      ("kind", toJson expectedKind), ("level_parameters", toJson (info.levelParams.map Name.toString)),
      ("type_fingerprint", toJson ((hash info.type).toNat)), ("type", toJson signature)]
    logInfo m!"TRINE_PAIR_SQUARE_PUBLIC {row.compress}"
  let mut authoredPrivate : Array Name := #[]
  for (userName, owner, expectedKind) in privateHeads do
    let name ← resolvePrivate owner userName
    unless owners.contains owner && !(authoredPrivate.contains name) &&
        kindOf (fullEnv.find? name).get! == expectedKind do
      throwError m!"Incorrect authored private head: {name}"
    authoredPrivate := authoredPrivate.push name
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("source_name", toJson userName.toString), ("kind", toJson expectedKind)]
    logInfo m!"TRINE_PAIR_SQUARE_PRIVATE {row.compress}"
  -- Independently compare the complete per-owner kernel table with the
  -- effective environment. A name coalesced with an unrelated origin is
  -- not silently deducted from these files' inventories.
  let ownerSet : Std.HashSet Name := owners.foldl (fun acc owner ↦ acc.insert owner) {}
  let namesByOrigin : Std.HashMap Name (Array Name) :=
    fullEnv.constants.fold (init := {}) fun buckets name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => buckets
      | some idx =>
        let owner := fullEnv.header.moduleNames[idx.toNat]!
        if ownerSet.contains owner then
          buckets.insert owner ((buckets.getD owner #[]).push name)
        else buckets
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (namesByOrigin.getD owner #[]).qsort Name.quickLt
    let some idx := fullEnv.getModuleIdx? owner |
      throwError m!"Unexpected missing owner {owner}"
    let data := fullEnv.header.moduleData[idx.toNat]!
    unless !names.isEmpty && names == data.constNames.qsort Name.quickLt &&
        data.constNames == data.constants.map (fun info ↦ info.name) do
      throwError m!"Incomplete or multiply owned implementation census: {owner}"
    let localPublic := required.filter (fun x ↦ x.2.1 == owner)
    let localPrivate := privateHeads.filter (fun x ↦ x.2.1 == owner)
    let localInstances := seenInstances.filter (fun n ↦ actualOrigin n == some owner)
    let localGuards := guarded.filter (fun n ↦ actualOrigin n == some owner)
    let expectedPrivate := if owner == owners[1]! || owner == owners[7]! then 1 else 0
    let expectedGuards := if owner == owners[4]! || owner == owners[5]! then 3
      else if owner == owners[6]! then 2 else 1
    let expectedDefinitions := if owner == owners[4]! then 2
      else if owner == owners[1]! || owner == owners[3]! then 1 else 0
    unless localPublic.size == expectedGuards + expectedDefinitions &&
        localPrivate.size == expectedPrivate && localGuards.size == expectedGuards &&
        localInstances.isEmpty do
      throwError m!"Wrong distribution of authored heads or literal guards for {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name || actualOrigin name != some owner then
        throwError m!"Duplicate or foreign declaration in {owner}: {name}"
      allNames := allNames.push name
      let some info := fullEnv.find? name |
        throwError m!"Missing declaration from full environment: {name}"
      if kindOf info == "axiom" || !(closedExpr info.type) then
        throwError m!"New axiom or open declaration type: {name}"
      if let some value := info.value? (allowOpaque := true) then
        unless closedExpr value do
          throwError m!"Open declaration body: {name}"
      else if kindOf info == "theorem" || kindOf info == "definition" || kindOf info == "opaque" then
        throwError m!"Missing body in full inspection of proof, definition or opaque: {name}"
      let axioms ← collectAxioms name
      -- Source #guard_msgs fixes printed order; the traversal independently
      -- checks the exact set, for each of the fourteen guarded theorems.
      if guarded.contains name then
        unless axioms.size == allowed.size && allowed.all (fun ax ↦ axioms.contains ax) do
          throwError m!"Guarded head does not use exactly the three expected axioms: {name}"
      for ax in axioms do
        unless allowed.contains ax do
          throwError m!"Unexpected recursive axiom {ax} at {name}"
        unless moduleAxioms.contains ax do
          moduleAxioms := moduleAxioms.push ax
        unless observedAxioms.contains ax do
          observedAxioms := observedAxioms.push ax
      let row := Json.mkObj [
        ("name", toJson name.toString), ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)), ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("generated_or_auxiliary", toJson (!(seenPublic.contains name || authoredPrivate.contains name))),
        ("required_public", toJson (seenPublic.contains name)),
        ("source_instance", toJson (seenInstances.contains name)),
        ("authored_private", toJson (authoredPrivate.contains name)),
        ("literal_guard", toJson (guarded.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"TRINE_PAIR_SQUARE_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson localPublic.size),
      ("generated_or_auxiliary", toJson (names.size - (localPublic.size + localPrivate.size))),
      ("required_theorems", toJson ((localPublic.filter (fun x ↦ x.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((localPublic.filter (fun x ↦ x.2.2 == "definition")).size)),
      ("source_instances", toJson localInstances.size),
      ("authored_private", toJson localPrivate.size),
      ("literal_guard_heads", toJson localGuards.size),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"TRINE_PAIR_SQUARE_ORIGIN {summary.compress}"
  for name in seenPublic ++ authoredPrivate do
    unless allNames.contains name do
      throwError m!"Authored declaration escaped inventory: {name}"
  unless observedAxioms.size == allowed.size && allowed.all (fun ax ↦ observedAxioms.contains ax) do
    throwError "Incorrect total recursive axiom union for retained trine pair-square inputs"
  let total := Json.mkObj [
    ("modules", toJson owners.size),
    ("implementation_edges", toJson explicitEdgeCount),
    ("audit_edges", toJson expectedAudit.size),
    ("contract_fields", toJson fields.size),
    ("terminal_type_heads", toJson terminalRefs.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson seenPublic.size),
    ("generated_or_auxiliary", toJson (allNames.size - (seenPublic.size + authoredPrivate.size))),
    ("required_theorems", toJson ((required.filter (fun r ↦ r.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun r ↦ r.2.2 == "definition")).size)),
    ("source_instances", toJson seenInstances.size),
    ("authored_private", toJson authoredPrivate.size),
    ("literal_guard_heads", toJson seenGuards.size),
    ("terminals", toJson (guarded.map Name.toString)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"TRINE_PAIR_SQUARE_TOTAL {total.compress}"
