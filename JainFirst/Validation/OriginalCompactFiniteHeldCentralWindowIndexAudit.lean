module

public import JainFirst.Validation.OriginalCompactHeldProfileWindowMass
public import JainFirst.Validation.OriginalCompactFiniteHeldCompletedWindow
public import JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg
public import JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound
public import JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy
public import JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval
public import JainFirst.Validation.OriginalCompactFiniteHeldActualCollars
public import JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip
public import JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndex
import all JainFirst.Validation.OriginalCompactHeldProfileWindowMass
import all JainFirst.Validation.OriginalCompactFiniteHeldCompletedWindow
import all JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg
import all JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound
import all JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy
import all JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval
import all JainFirst.Validation.OriginalCompactFiniteHeldActualCollars
import all JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip
import all JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndex
import Lean

/-!
Audit one supplied finite compact central profile and the state bound.
The filled strip, window mass and state derivative use the same zero clock,
complete chord paths and held parameter. The concentration threshold is
not the analytic weight. This does not select a profile, prove zero defect
or classify all levels. Audit every origin, including generated names.
-/

open Lean Elab Command

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Validation.OriginalCompactHeldProfileWindowMass,
    `JainFirst.Validation.OriginalCompactFiniteHeldCompletedWindow,
    `JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg,
    `JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound,
    `JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy,
    `JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval,
    `JainFirst.Validation.OriginalCompactFiniteHeldActualCollars,
    `JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip,
    `JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndex]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.compact_profile_window_mass, `JainFirst.Validation.OriginalCompactHeldProfileWindowMass, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_completed_window_mass, `JainFirst.Validation.OriginalCompactFiniteHeldCompletedWindow, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.compactZeroNeckIndexLpFour, `JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.compactZeroNeckIndexStateNormedSpace, `JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg, "definition"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.compact_zero_neck_state_index_nonneg, `JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.heldFiniteNeckIndexLpFour, `JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.heldFiniteNeckIndexStateNormedSpace, `JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound, "definition"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.compact_finite_neck_state_index_lower_bound, `JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_energy, `JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_removal, `JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval, "theorem"),
    (`JainFirst.Unconditional.ContinuationChordEnds.finite_held_limitLevelsComplete, `JainFirst.Validation.OriginalCompactFiniteHeldActualCollars, "theorem"),
    (`JainFirst.Unconditional.ContinuationChordEnds.finite_ordinary_limitLevelsComplete, `JainFirst.Validation.OriginalCompactFiniteHeldActualCollars, "theorem"),
    (`JainFirst.Unconditional.ContinuationChordEnds.finite_selected_limitLevelsComplete, `JainFirst.Validation.OriginalCompactFiniteHeldActualCollars, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_central_strip, `JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.heldCentralWindowIndexLpFour, `JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndex, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.heldCentralWindowIndexStateNormedSpace, `JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndex, "definition"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_central_window_and_index, `JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndex, "theorem")]
  let privateHeads : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.compactFamily_window_density_joint, `JainFirst.Validation.OriginalCompactHeldProfileWindowMass, "theorem"),
    (`JainFirst.Unconditional.RelativeParameterRegularity.held_finite_neck_column, `JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound, "theorem"),
    (`JainFirst.Unconditional.CompactHomotopyEquationPassage.held_profile_density_point, `JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy, "theorem")]
  let sourceInstances : Array Name := #[
    `JainFirst.Unconditional.RelativeContinuationFredholm.compactZeroNeckIndexLpFour,
    `JainFirst.Unconditional.RelativeContinuationFredholm.compactZeroNeckIndexStateNormedSpace,
    `JainFirst.Unconditional.RelativeParameterRegularity.heldFiniteNeckIndexLpFour,
    `JainFirst.Unconditional.RelativeParameterRegularity.heldFiniteNeckIndexStateNormedSpace,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.heldCentralWindowIndexLpFour,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.heldCentralWindowIndexStateNormedSpace]
  let guarded : Array Name := #[
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.compact_profile_window_mass,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_completed_window_mass,
    `JainFirst.Unconditional.RelativeContinuationFredholm.compact_zero_neck_state_index_nonneg,
    `JainFirst.Unconditional.RelativeParameterRegularity.compact_finite_neck_state_index_lower_bound,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_energy,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_removal,
    `JainFirst.Unconditional.ContinuationChordEnds.finite_held_limitLevelsComplete,
    `JainFirst.Unconditional.ContinuationChordEnds.finite_ordinary_limitLevelsComplete,
    `JainFirst.Unconditional.ContinuationChordEnds.finite_selected_limitLevelsComplete,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_profile_central_strip,
    `JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_central_window_and_index]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  -- Only implicit Init imports are outside this literal ordered roster.
  let directEdgeRows : Array Import → Array (Name × Bool × Bool) := fun xs ↦
    (xs.filter (fun i ↦ i.module != `Init)).map (fun i ↦ (i.module, i.isExported, i.importAll))
  let expectedAudit : Array (Name × Bool × Bool) := #[
    (`JainFirst.Validation.OriginalCompactHeldProfileWindowMass, true, false),
    (`JainFirst.Validation.OriginalCompactFiniteHeldCompletedWindow, true, false),
    (`JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg, true, false),
    (`JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound, true, false),
    (`JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy, true, false),
    (`JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval, true, false),
    (`JainFirst.Validation.OriginalCompactFiniteHeldActualCollars, true, false),
    (`JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip, true, false),
    (`JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndex, true, false),
    (`JainFirst.Validation.OriginalCompactHeldProfileWindowMass, false, true),
    (`JainFirst.Validation.OriginalCompactFiniteHeldCompletedWindow, false, true),
    (`JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg, false, true),
    (`JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound, false, true),
    (`JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy, false, true),
    (`JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval, false, true),
    (`JainFirst.Validation.OriginalCompactFiniteHeldActualCollars, false, true),
    (`JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip, false, true),
    (`JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndex, false, true),
    (`Lean, false, false)]
  let recordedImports : Array (Name × Array (Name × Bool × Bool)) := #[
    (`JainFirst.Validation.OriginalCompactHeldProfileWindowMass, #[
      (`JainFirst.Unconditional.MovingHomotopyLevels.Mass, true, false),
      (`JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients, true, false),
      (`JainFirst.Unconditional.ContinuationHomotopySmallEnergy.PhysicalFamily, true, false),
      (`JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence, false, true),
      (`JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy, false, true),
      (`JainFirst.StripCompactnessRescaling, false, true),
      (`TauCeti.Geometry.Manifold.DifferentialForm.Continuity, false, false),
      (`TauCeti.Topology.VectorBundle.Trivialization, false, false),
      (`Mathlib.MeasureTheory.Integral.DominatedConvergence, false, false),
      (`Mathlib.Topology.VectorBundle.Basic, false, false),
      (`Mathlib.Geometry.Manifold.IsManifold.Basic, false, false)]),
    (`JainFirst.Validation.OriginalCompactFiniteHeldCompletedWindow, #[
      (`JainFirst.Validation.OriginalCompactHeldProfileWindowMass, true, false),
      (`JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite, true, false),
      (`JainFirst.Unconditional.ContinuationChordMatching.Energy, true, false),
      (`JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore, false, true),
      (`JainFirst.Floer.ContinuationCore, false, true)]),
    (`JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg, #[
      (`JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication, true, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, true, false),
      (`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index, true, false)]),
    (`JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound, #[
      (`JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual, true, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, true, false),
      (`JainFirst.ParametricTransversality, true, false),
      (`TauCeti.Analysis.Fredholm.Stabilization, true, false),
      (`TauCeti.Analysis.Fredholm.Parametric, true, false),
      (`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index, true, false),
      (`Mathlib.Analysis.Normed.Operator.Fredholm.Basic, true, false),
      (`JainFirst.Floer.ContinuationCore, false, true),
      (`JainFirst.NativeInterface.V2.Strips, false, true),
      (`JainFirst.NativeInterface.V2.Application, false, true),
      (`JainFirst.Floer.V4.PairExistence.GraphLagrangians, false, true),
      (`JainFirst.Pairwise.NativeCylindricalEndsSpectral, false, true),
      (`JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, false, true)]),
    (`JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy, #[
      (`JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite, true, false),
      (`JainFirst.Unconditional.MovingHomotopyLevels.Charge, true, false),
      (`JainFirst.Unconditional.ContinuationRemovable.RemovalEnergy, true, false),
      (`JainFirst.Validation.OriginalCompactHeldProfileWindowMass, false, true),
      (`JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence, false, true),
      (`JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy, false, true),
      (`JainFirst.StripCompactnessRescaling, false, true),
      (`JainFirst.Floer.ContinuationCore, false, true)]),
    (`JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval, #[
      (`JainFirst.Validation.OriginalCompactFiniteHeldProfileEnergy, true, false),
      (`JainFirst.Unconditional.ContinuationRemovable.CompactRemovedLevelsPaper, true, false),
      (`JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInputCore, false, true)]),
    (`JainFirst.Validation.OriginalCompactFiniteHeldActualCollars, #[
      (`JainFirst.Unconditional.ContinuationChordEnds.Paper, true, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationCompactRelative, true, false),
      (`JainFirst.NativeInterface.V2.Application, false, true),
      (`JainFirst.Floer.V4.Cards.Generators2Branes, false, true),
      (`JainFirst.Pairwise.NativeCylindricalEndsLagrangian, false, true),
      (`JainFirst.Pairwise.CylindricalGraphBraneAttachment, false, true),
      (`Mathlib.Tactic.Linarith, false, false)]),
    (`JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip, #[
      (`JainFirst.Validation.OriginalCompactFiniteHeldProfileRemoval, true, false),
      (`JainFirst.Validation.OriginalCompactFiniteHeldActualCollars, true, false),
      (`JainFirst.Unconditional.ContinuationChordMatching.Complete, true, false)]),
    (`JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndex, #[
      (`JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip, true, false),
      (`JainFirst.Validation.OriginalCompactFiniteHeldCompletedWindow, true, false),
      (`JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg, true, false),
      (`JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound, true, false),
      (`JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual, true, false),
      (`JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication, true, false),
      (`JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction, true, false),
      (`JainFirst.Floer.ContinuationCore, false, true),
      (`JainFirst.NativeInterface.V2.Strips, false, true),
      (`JainFirst.NativeInterface.V2.Application, false, true),
      (`JainFirst.Floer.V4.PairExistence.GraphLagrangians, false, true),
      (`JainFirst.Pairwise.NativeCylindricalEndsSpectral, false, true),
      (`JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier, false, true)])]
  unless fullEnv.header.mainModule == `JainFirst.Validation.OriginalCompactFiniteHeldCentralWindowIndexAudit &&
      fullEnv.header.isModule && directEdgeRows env.imports == expectedAudit &&
      !(env.imports.any (fun i ↦ i.module != `Init && i.isMeta)) do
    throwError "Unexpected compact finite central window-index audit module or direct imports"
  unless owners.size == 9 && recordedImports.map Prod.fst == owners &&
      required.size == 17 && privateHeads.size == 3 && sourceInstances.size == 6 &&
      guarded.size == 11 && expectedAudit.size == 19 &&
      (required.filter (fun r ↦ r.2.2 == "theorem")).size == 14 &&
      (required.filter (fun r ↦ r.2.2 == "definition")).size == 3 &&
      privateHeads.all (fun r ↦ r.2.2 == "theorem") do
    throwError "Wrong compact finite central window-index audit manifest size, kind or origin order"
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
      throwError m!"Duplicate compact finite central window-index implementation module: {owner}"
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
    logInfo m!"COMPACT_FINITE_HELD_CENTRAL_WINDOW_INDEX_IMPORTS {row.compress}"
  unless explicitEdgeCount == 66 do
    throwError "Different compact finite central window-index implementation import count"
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
    unless seenInstances.contains name || seenGuards.contains name do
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
    logInfo m!"COMPACT_FINITE_HELD_CENTRAL_WINDOW_INDEX_PUBLIC {row.compress}"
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
    logInfo m!"COMPACT_FINITE_HELD_CENTRAL_WINDOW_INDEX_PRIVATE {row.compress}"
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
    let expectedInstances :=
      if owner == owners[2]! || owner == owners[3]! || owner == owners[8]! then 2 else 0
    let expectedPrivate :=
      if owner == owners[0]! || owner == owners[3]! || owner == owners[4]! then 1 else 0
    let expectedGuards := if owner == owners[6]! then 3 else 1
    unless localPublic.size == expectedGuards + expectedInstances &&
        localPrivate.size == expectedPrivate && localGuards.size == expectedGuards &&
        localInstances.size == expectedInstances do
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
      -- checks the exact set, for each of the eleven guarded theorems.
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
      logInfo m!"COMPACT_FINITE_HELD_CENTRAL_WINDOW_INDEX_AXIOMS {row.compress}"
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
    logInfo m!"COMPACT_FINITE_HELD_CENTRAL_WINDOW_INDEX_ORIGIN {summary.compress}"
  for name in seenPublic ++ authoredPrivate do
    unless allNames.contains name do
      throwError m!"Authored declaration escaped inventory: {name}"
  unless observedAxioms.size == allowed.size && allowed.all (fun ax ↦ observedAxioms.contains ax) do
    throwError "Incorrect total recursive axiom union for compact finite central window-index inputs"
  let total := Json.mkObj [
    ("modules", toJson owners.size),
    ("implementation_edges", toJson explicitEdgeCount),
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
  logInfo m!"COMPACT_FINITE_HELD_CENTRAL_WINDOW_INDEX_TOTAL {total.compress}"
